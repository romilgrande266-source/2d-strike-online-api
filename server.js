// Mini Strike Online API — Node.js 20+, in-memory matchmaking/social service.
// Deploy behind HTTPS. For production, replace in-memory maps with PostgreSQL/Redis.
"use strict";
const http = require("node:http");
const crypto = require("node:crypto");
const PORT = Number(process.env.PORT || 8080);
const MAX_PLAYERS = 10;
const GAME_TICKET_SECRET = process.env.GAME_TICKET_SECRET || "";   // same value as STRIKE_TICKET_SECRET on the game server
const GAME_SERVER_ADDRESS = process.env.GAME_SERVER_ADDRESS || ""; // public address of the dedicated game server (VPS IP or host name)
const GAME_SERVER_PORT = Number(process.env.GAME_SERVER_PORT || 24580);
const TICKET_TTL_S = 3600;
const DEFAULT_SETTINGS = {mode:"bomb",bots:true,team_size:2,rounds:8,kill_limit:30,difficulty:2,map:0};
function cleanSettings(input, base){
  const s={...base};
  const int=(v,lo,hi)=>{const n=Math.trunc(Number(v));return (n>=lo&&n<=hi)?n:null;};
  if(input.mode!==undefined){ if(!["bomb","tdm"].includes(String(input.mode))) return null; s.mode=String(input.mode); }
  if(input.bots!==undefined) s.bots=Boolean(input.bots);
  if(input.team_size!==undefined){ const n=int(input.team_size,1,5); if(n===null) return null; s.team_size=n; }
  if(input.rounds!==undefined){ const n=int(input.rounds,1,15); if(n===null) return null; s.rounds=n; }
  if(input.kill_limit!==undefined){ const n=int(input.kill_limit,5,100); if(n===null) return null; s.kill_limit=n; }
  if(input.difficulty!==undefined){ const n=int(input.difficulty,0,3); if(n===null) return null; s.difficulty=n; }
  if(input.map!==undefined){ const n=int(input.map,0,2); if(n===null) return null; s.map=n; }
  return s;
}
const players = new Map(); // token -> {token, username, lastSeen}
const friends = new Map(); // token -> Set(username)
const requests = new Map(); // targetToken -> [{fromToken, fromName, createdAt}]
const rooms = new Map(); // roomId -> room
const nameToToken = () => {
  const m = new Map();
  for (const [t,p] of players) m.set(p.username.toLowerCase(), t);
  return m;
};
const cleanName = s => String(s || "").trim().replace(/[^a-zA-Z0-9_ -]/g,"").slice(0,16);
const send = (res, code, obj) => { const b=Buffer.from(JSON.stringify(obj)); res.writeHead(code,{"content-type":"application/json","content-length":b.length,"access-control-allow-origin":"*","access-control-allow-headers":"content-type,x-player-token","access-control-allow-methods":"GET,POST,DELETE,OPTIONS"}); res.end(b); };
const body = req => new Promise((resolve,reject)=>{let d="";req.on("data",c=>{d+=c;if(d.length>1e6) reject(new Error("body too large"));});req.on("end",()=>{try{resolve(d?JSON.parse(d):{});}catch(e){reject(e);}});});
function auth(req){ const t=String(req.headers["x-player-token"]||""); const p=players.get(t); if(p) p.lastSeen=Date.now(); return p; }
function playerView(p){return {username:p.username,online:Date.now()-p.lastSeen<45000};}
function roomView(r){return {id:r.id,host:r.host,members:r.members.map(m=>({...m})),maxPlayers:MAX_PLAYERS,state:r.state,gameServer:r.gameServer,settings:r.settings||DEFAULT_SETTINGS};}
function getRoomFor(token){for(const r of rooms.values())if(r.members.some(m=>m.token===token))return r;return null;}
function fail(res,msg,status=400){send(res,status,{ok:false,error:msg});}
async function handler(req,res){
 if(req.method==="OPTIONS"){res.writeHead(204,{"access-control-allow-origin":"*","access-control-allow-headers":"content-type,x-player-token","access-control-allow-methods":"GET,POST,DELETE,OPTIONS"});return res.end();}
 const url=new URL(req.url,"http://localhost"); const path=url.pathname; let data={};
 try{if(req.method==="POST")data=await body(req);}catch(e){return fail(res,"Invalid JSON request.");}
 if(path==="/health")return send(res,200,{ok:true,service:"mini-strike-online",players:players.size,rooms:rooms.size});
 if(path==="/api/register"&&req.method==="POST"){
  const username=cleanName(data.username); if(username.length<3)return fail(res,"Username must be 3–16 characters.");
  let token=String(data.token||"");
  if(token && players.has(token) && players.get(token).username.toLowerCase()!==username.toLowerCase())
   return fail(res,"That saved session belongs to a different username.",409);
  if(!token || !players.has(token)) token=crypto.randomBytes(24).toString("hex");
  const used=nameToToken().get(username.toLowerCase()); if(used&&used!==token)return fail(res,"That username is already registered. Choose another username.",409);
  const p={token,username,lastSeen:Date.now()};players.set(token,p); if(!friends.has(token))friends.set(token,new Set()); if(!requests.has(token))requests.set(token,[]);
  return send(res,200,{ok:true,token,player:playerView(p)});
 }
 const me=auth(req); if(!me)return fail(res,"Register first or reconnect with your player token.",401);
 if(path==="/api/me"&&req.method==="GET")return send(res,200,{ok:true,player:playerView(me)});
 if(path==="/api/players"&&req.method==="GET"){
  const q=String(url.searchParams.get("username")||"").toLowerCase();
  const list=[...players.values()].filter(p=>p.token!==me.token&&(!q||p.username.toLowerCase().includes(q))).slice(0,30).map(playerView);
  return send(res,200,{ok:true,players:list});
 }
 if(path==="/api/friends"&&req.method==="GET"){
  const fs=[...(friends.get(me.token)||[])].map(n=>{const t=nameToToken().get(n.toLowerCase());return t?playerView(players.get(t)):{username:n,online:false};});
  return send(res,200,{ok:true,friends:fs,requests:requests.get(me.token)||[]});
 }
 if(path==="/api/friends/request"&&req.method==="POST"){
  const target=nameToToken().get(cleanName(data.username).toLowerCase()); if(!target)return fail(res,"Player not found.");
  if(target===me.token)return fail(res,"You cannot add yourself.");
  if(friends.get(me.token).has(players.get(target).username))return fail(res,"Already friends.");
  const arr=requests.get(target)||[]; if(!arr.some(x=>x.fromToken===me.token))arr.push({fromToken:me.token,fromName:me.username,createdAt:Date.now()});
  requests.set(target,arr); return send(res,200,{ok:true,message:"Friend request sent."});
 }
 if(path==="/api/friends/respond"&&req.method==="POST"){
  const from=String(data.fromToken||""); const accept=!!data.accept; const arr=requests.get(me.token)||[]; const idx=arr.findIndex(x=>x.fromToken===from);
  if(idx<0)return fail(res,"Friend request not found.");
  const reqObj=arr.splice(idx,1)[0];requests.set(me.token,arr);
  if(accept){const other=players.get(from);if(other){friends.get(me.token).add(other.username);friends.get(from).add(me.username);}}
  return send(res,200,{ok:true,message:accept?"Friend added.":"Request rejected."});
 }
 if(path.startsWith("/api/friends/")&&req.method==="DELETE"){
  const name=decodeURIComponent(path.slice("/api/friends/".length)); friends.get(me.token).delete(name);
  const t=nameToToken().get(name.toLowerCase()); if(t)friends.get(t)?.delete(me.username);
  return send(res,200,{ok:true});
 }
 if(path==="/api/rooms"&&req.method==="POST"){
  if(getRoomFor(me.token))return fail(res,"Leave your current room first.");
  let id;for(let i=0;i<100;i++){id=String(crypto.randomInt(1000,10000));if(!rooms.has(id))break;}
  if(rooms.has(id))return fail(res,"Could not allocate a room. Try again.",503);
  const r={id,host:me.username,state:"lobby",gameServer:process.env.GAME_SERVER_ADDRESS||"",members:[{token:me.token,username:me.username,team:"BLUE",ready:false,host:true}],settings:{...DEFAULT_SETTINGS}};rooms.set(id,r);
  return send(res,201,{ok:true,room:roomView(r)});
 }
 if(path==="/api/rooms/join"&&req.method==="POST"){
  const id=String(data.id||""); if(!/^\d{4}$/.test(id))return fail(res,"Room ID must be exactly four digits.");
  const r=rooms.get(id);if(!r)return fail(res,"Room ID is invalid or unavailable.",404);
  if(r.state!=="lobby")return fail(res,"Match already started.");
  if(r.members.length>=MAX_PLAYERS)return fail(res,"Room is full (10 players).");
  if(getRoomFor(me.token))return fail(res,"Leave your current room first.");
  r.members.push({token:me.token,username:me.username,team:r.members.filter(x=>x.team==="BLUE").length<=r.members.filter(x=>x.team==="RED").length?"BLUE":"RED",ready:false,host:false});
  return send(res,200,{ok:true,room:roomView(r)});
 }
 const rm=path.match(/^\/api\/rooms\/(\d{4})$/);
 if(rm&&req.method==="GET"){const r=rooms.get(rm[1]);if(!r||!r.members.some(m=>m.token===me.token))return fail(res,"Room not found.",404);return send(res,200,{ok:true,room:roomView(r)});}
 if(path==="/api/rooms/team"&&req.method==="POST"){
  const r=getRoomFor(me.token);if(!r)return fail(res,"You are not in a room.");const m=r.members.find(x=>x.token===me.token);const team=String(data.team||"");
  if(!["BLUE","RED"].includes(team))return fail(res,"Invalid team.");
  if(r.members.filter(x=>x.team===team&&x.token!==me.token).length>=((r.settings||DEFAULT_SETTINGS).team_size))return fail(res,"That team is full.");
  m.team=team;m.ready=false;return send(res,200,{ok:true,room:roomView(r)});
 }
 if(path==="/api/rooms/ready"&&req.method==="POST"){
  const r=getRoomFor(me.token);if(!r)return fail(res,"You are not in a room.");r.members.find(x=>x.token===me.token).ready=!!data.ready;return send(res,200,{ok:true,room:roomView(r)});
 }
 if(path==="/api/rooms/kick"&&req.method==="POST"){
  const r=getRoomFor(me.token);if(!r||r.host!==me.username)return fail(res,"Only the host can kick players.",403);
  r.members=r.members.filter(x=>x.username!==String(data.username||"")||x.host);return send(res,200,{ok:true,room:roomView(r)});
 }
 if(path==="/api/rooms/start"&&req.method==="POST"){
  const r=getRoomFor(me.token);if(!r||r.host!==me.username)return fail(res,"Only the host can start.",403);
  const minPlayers=(r.settings||DEFAULT_SETTINGS).bots?1:2;if(r.members.length<minPlayers)return fail(res,minPlayers===1?"Add at least one player.":"At least two players are required.");
  if(r.members.some(x=>!x.ready))return fail(res,"Everyone must be ready.");
  r.state="starting";return send(res,200,{ok:true,room:roomView(r),message:GAME_TICKET_SECRET&&GAME_SERVER_ADDRESS?"Room starting. Everyone is being sent to the game server.":"Room marked ready, but the game server is not configured yet."});
 }
 if(path==="/api/rooms/settings"&&req.method==="POST"){
  const r=getRoomFor(me.token);if(!r||r.host!==me.username)return fail(res,"Only the host can change settings.",403);
  if(r.state!=="lobby")return fail(res,"Settings can be changed only before the match starts.");
  const next=cleanSettings(data||{},r.settings||DEFAULT_SETTINGS);
  if(!next)return fail(res,"Invalid setting value.");
  r.settings=next;r.members.forEach(m=>{m.ready=false;});
  return send(res,200,{ok:true,room:roomView(r)});
 }
 if(path==="/api/rooms/leave"&&req.method==="POST"){
  const r=getRoomFor(me.token);if(!r)return send(res,200,{ok:true});
  r.members=r.members.filter(x=>x.token!==me.token);
  if(r.members.length===0||r.host===me.username)rooms.delete(r.id);
  else if(r.members.length)r.members[0].host=true, r.host=r.members[0].username;
  return send(res,200,{ok:true});
 }
 if(path==="/api/rooms/invite"&&req.method==="POST"){
  const target=nameToToken().get(cleanName(data.username).toLowerCase());const r=getRoomFor(me.token);
  if(!target||!r)return fail(res,"Friend or room not found.");
  if(!(friends.get(me.token)||new Set()).has(players.get(target).username))return fail(res,"You can invite friends only.");
  const arr=requests.get(target)||[];arr.push({fromToken:me.token,fromName:me.username,roomId:r.id,invite:true,createdAt:Date.now()});requests.set(target,arr);
  return send(res,200,{ok:true,message:"Room invitation sent."});
 }
 if(path==="/api/rooms/ticket"&&req.method==="POST"){
  const r=getRoomFor(me.token);if(!r)return fail(res,"You are not in a room.");
  if(r.state!=="starting")return fail(res,"The room has not started yet.");
  if(!GAME_TICKET_SECRET||!GAME_SERVER_ADDRESS)return fail(res,"The game server is not configured yet.",503);
  const m=r.members.find(x=>x.token===me.token);
  const payload={r:r.id,u:me.username,t:m.team,e:Math.floor(Date.now()/1000)+TICKET_TTL_S,s:r.settings||DEFAULT_SETTINGS};
  const b=Buffer.from(JSON.stringify(payload)).toString("base64");
  const sig=crypto.createHmac("sha256",GAME_TICKET_SECRET).update(b).digest("hex");
  return send(res,200,{ok:true,address:GAME_SERVER_ADDRESS,port:GAME_SERVER_PORT,ticket:b+"."+sig,expires:payload.e});
 }
 return fail(res,"Unknown endpoint.",404);
}
setInterval(()=>{const now=Date.now();for(const [id,r] of rooms){r.members=r.members.filter(m=>players.has(m.token)&&now-players.get(m.token).lastSeen<120000);if(!r.members.length)rooms.delete(id);else if(!r.members.some(m=>m.username===r.host)){r.host=r.members[0].username;r.members[0].host=true;}}},30000).unref();
http.createServer(handler).listen(PORT,"0.0.0.0",()=>console.log(`Mini Strike API listening on ${PORT}`));
