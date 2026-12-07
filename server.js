// Mini Strike Online API — Node.js 20+, in-memory accounts, sessions, friends and rooms.
// Deploy behind HTTPS. For production, replace the in-memory maps with PostgreSQL/Redis.
"use strict";
const http = require("node:http");
const crypto = require("node:crypto");
const PORT = Number(process.env.PORT || 8080);
const ADMIN_KEY = process.env.ADMIN_KEY || ""; // secret key for the private /admin page; empty = the page is off
const MAX_PLAYERS = 10;
const MAX_MAP = 12; // playable maps are 0..12 in the game (MapData.count() - 1); 13 is the practice-only Training Range
const PASSWORD_MIN = 6;
const PASSWORD_MAX = 100;
const GAME_TICKET_SECRET = process.env.GAME_TICKET_SECRET || ""; // same value as the game server's STRIKE_TICKET_SECRET
const GAME_SERVER_ADDRESS = process.env.GAME_SERVER_ADDRESS || ""; // host only, no https://
const GAME_SERVER_PORT = Number(process.env.GAME_SERVER_PORT || 443);
const LOBBY_TIMEOUT_MS = 120000;   // a lobby member is dropped after 2 minutes without a request
const MATCH_TIMEOUT_MS = 30*60000; // a match runs on the game server (no API calls), so its members are kept longer
const SESSION_IDLE_MS = 24*3600000; // a login session expires after a day without a request
const ONLINE_MS = 45000;           // a player counts as online for 45 seconds after a request
const DEFAULT_SETTINGS = {mode:"bomb",bots:true,team_size:2,rounds:8,kill_limit:30,difficulty:2,map:0};
// Friends, requests and accounts are keyed by the lower-case username, so they survive logging out and back in.
const accounts = new Map(); // lower(username) -> {username, salt, hash}
const sessions = new Map(); // session token -> {token, username, lastSeen}
const friends = new Map();  // lower(username) -> Set(username)
const requests = new Map(); // lower(username) -> [{fromName, createdAt} or {fromName, roomId, invite:true, createdAt}]
const rooms = new Map();    // roomId -> room
const key = s => String(s).toLowerCase();
const cleanName = s => String(s || "").trim().replace(/[^a-zA-Z0-9_ -]/g,"").slice(0,16);
const send = (res, code, obj) => { const b=Buffer.from(JSON.stringify(obj)); res.writeHead(code,{"content-type":"application/json","content-length":b.length,"access-control-allow-origin":"*","access-control-allow-headers":"content-type,x-player-token","access-control-allow-methods":"GET,POST,DELETE,OPTIONS"}); res.end(b); };
const body = req => new Promise((resolve,reject)=>{let d="";req.on("data",c=>{d+=c;if(d.length>1e6) reject(new Error("body too large"));});req.on("end",()=>{try{resolve(d?JSON.parse(d):{});}catch(e){reject(e);}});});
function sessionFor(req){ const t=String(req.headers["x-player-token"]||""); const s=sessions.get(t); if(s) s.lastSeen=Date.now(); return s; }
function isOnline(username){ const k=key(username); for(const s of sessions.values()) if(key(s.username)===k && Date.now()-s.lastSeen<ONLINE_MS) return true; return false; }
function playerView(username){return {username,online:isOnline(username)};}
function roomView(r){return {id:r.id,host:r.host,members:r.members.map(m=>({username:m.username,team:m.team,ready:m.ready,host:m.host})),maxPlayers:MAX_PLAYERS,state:r.state,gameServer:r.gameServer,settings:r.settings};}
// Signed ticket for the game server: "<base64 JSON payload>.<hex HMAC-SHA256 of the payload>" (see net.gd _read_ticket).
function makeTicket(payload){const b=Buffer.from(JSON.stringify(payload)).toString("base64");return b+"."+crypto.createHmac("sha256",GAME_TICKET_SECRET).update(b).digest("hex");}
function getRoomFor(token){for(const r of rooms.values())if(r.members.some(m=>m.token===token))return r;return null;}
function currentRoom(token){const r=getRoomFor(token);return r?roomView(r):null;}
function fail(res,msg,status=400){send(res,status,{ok:false,error:msg});}
// Passwords are stored as a salted scrypt hash, never in plain text.
function hashPassword(password, salt){return crypto.scryptSync(password, salt, 32).toString("hex");}
function checkPassword(acc, password){
 const h=Buffer.from(hashPassword(password, acc.salt),"hex"), e=Buffer.from(acc.hash,"hex");
 return h.length===e.length && crypto.timingSafeEqual(h,e);
}
function openSession(username){
 const token=crypto.randomBytes(24).toString("hex");
 sessions.set(token,{token,username,lastSeen:Date.now()});
 return token;
}
// Removes the player from their room. If the host leaves, the next player becomes host and the room stays open.
function leaveRoom(me){
 const r=getRoomFor(me.token); if(!r) return;
 r.members=r.members.filter(x=>x.token!==me.token);
 // A player who leaves a room whose match already started may join it again with REJOIN ROOM (see /api/rooms/join).
 if(r.state==="starting"){ r.rejoinable=r.rejoinable||new Set(); r.rejoinable.add(me.token); }
 // The player no longer needs invites to the room they just left.
 const mine=requests.get(key(me.username))||[]; requests.set(key(me.username), mine.filter(x=>!(x.invite&&x.roomId===r.id)));
 // The host leaving passes the host to the next player. The room closes only when nobody is left in it.
 if(r.members.length>0&&r.host===me.username){ r.host=r.members[0].username; r.members.forEach(m=>{m.host=m.username===r.host;}); }
 if(r.members.length===0) rooms.delete(r.id);
}
function removeFromSet(set, name){ for(const n of set) if(key(n)===key(name)) set.delete(n); }
const escHtml = s => String(s).replace(/[&<>"']/g, c => ({"&":"&amp;","<":"&lt;",">":"&gt;","\"":"&quot;","'":"&#39;"})[c]);
// True only when the given key matches ADMIN_KEY exactly (constant-time compare). An empty ADMIN_KEY turns the admin page off.
const adminKeyOk = given => { if(!ADMIN_KEY) return false; const g=Buffer.from(String(given||"")), w=Buffer.from(ADMIN_KEY); return g.length===w.length && crypto.timingSafeEqual(g,w); };
// Small script for the admin page's Delete buttons. It reads the key from the page URL and asks for confirmation first.
const adminScript="<script>async function delAcc(b){var u=b.getAttribute('data-user');if(!confirm('Delete '+u+'? This cannot be undone.'))return;var k=new URLSearchParams(location.search).get('key')||'';var r=await fetch('/admin/delete',{method:'POST',headers:{'content-type':'application/json'},body:JSON.stringify({key:k,username:u})});var j=await r.json().catch(function(){return {};});if(!r.ok){alert(j.error||'Failed.');return;}location.reload();}function restoreBackup(){var f=document.getElementById('restoreFile').files[0];if(!f){alert('Choose the backup .json file first.');return;}var rd=new FileReader();rd.onload=async function(){var data;try{data=JSON.parse(rd.result);}catch(e){alert('That file is not valid JSON.');return;}var k=new URLSearchParams(location.search).get('key')||'';var r=await fetch('/admin/restore',{method:'POST',headers:{'content-type':'application/json'},body:JSON.stringify({key:k,data:data})});var j=await r.json().catch(function(){return {};});alert(j.message||j.error||'Done.');if(r.ok)location.reload();};rd.readAsText(f);}document.getElementById('dl').href='/admin/backup?key='+encodeURIComponent(new URLSearchParams(location.search).get('key')||'');</script>";
async function handler(req,res){
 if(req.method==="OPTIONS"){res.writeHead(204,{"access-control-allow-origin":"*","access-control-allow-headers":"content-type,x-player-token","access-control-allow-methods":"GET,POST,DELETE,OPTIONS"});return res.end();}
 const url=new URL(req.url,"http://localhost"); const path=url.pathname; let data={};
 try{if(req.method==="POST")data=await body(req);}catch(e){return fail(res,"Invalid JSON request.");}
 if(path==="/health")return send(res,200,{ok:true,service:"mini-strike-online",accounts:accounts.size,sessions:sessions.size,rooms:rooms.size});
 // Private admin page: /admin?key=ADMIN_KEY. It lists usernames and sign-up times only. Passwords are stored
 // as salted hashes and session tokens are never shown here.
 if(path==="/admin"&&req.method==="GET"){
  if(!ADMIN_KEY)return send(res,503,{ok:false,error:"Admin page is off. Set ADMIN_KEY on the server first."});
  if(!adminKeyOk(url.searchParams.get("key")))return send(res,401,{ok:false,error:"Wrong or missing key."});
  const phTime=t=>new Date(t+8*3600000).toISOString().replace("T"," ").slice(0,16)+" (PH)";
  const rows=[...accounts.values()].sort((a,b)=>(b.createdAt||0)-(a.createdAt||0))
   .map(a=>"<tr><td>"+escHtml(a.username)+"</td><td>"+(a.createdAt?phTime(a.createdAt):"(before this update)")+"</td><td><button data-user=\""+escHtml(a.username)+"\" onclick=\"delAcc(this)\">Delete</button></td></tr>").join("");
  const page="<!doctype html><html><head><meta charset=\"utf-8\"><meta name=\"viewport\" content=\"width=device-width,initial-scale=1\"><title>Mini Strike admin</title>"
   +"<style>body{font-family:system-ui,sans-serif;background:#111;color:#eee;padding:16px}table{border-collapse:collapse;width:100%}td,th{border-bottom:1px solid #333;padding:8px;text-align:left}</style></head>"
   +"<body><h2>Registered players: "+accounts.size+"</h2><p><a id=\"dl\" href=\"#\">Download backup</a></p><p><input type=\"file\" id=\"restoreFile\" accept=\".json,application/json\"> <button onclick=\"restoreBackup()\">Restore from backup</button></p><table><tr><th>Username</th><th>Registered</th><th></th></tr>"+rows+"</table>"+adminScript+"</body></html>";
  res.writeHead(200,{"content-type":"text/html; charset=utf-8","content-length":Buffer.byteLength(page),"cache-control":"no-store"});
  return res.end(page);
 }
 // Backup and restore. The free plan keeps accounts in memory, so a redeploy clears them. The backup file holds the
 // salted password hashes, friends and friend requests (no plain passwords, sessions or rooms). Keep the file private.
 if(path==="/admin/backup"&&req.method==="GET"){
  if(!ADMIN_KEY)return send(res,503,{ok:false,error:"Admin page is off. Set ADMIN_KEY on the server first."});
  if(!adminKeyOk(url.searchParams.get("key")))return send(res,401,{ok:false,error:"Wrong or missing key."});
  const text=JSON.stringify({version:1,savedAt:Date.now(),
   accounts:[...accounts.values()].map(a=>({username:a.username,salt:a.salt,hash:a.hash,createdAt:a.createdAt||0})),
   friends:Object.fromEntries([...friends.entries()].map(([k,set])=>[k,[...set]])),
   requests:Object.fromEntries([...requests.entries()].map(([k,list])=>[k,list.filter(x=>!x.invite).map(x=>({fromName:x.fromName,createdAt:x.createdAt||0}))]))});
  const day=new Date(Date.now()+8*3600000).toISOString().slice(0,10);
  res.writeHead(200,{"content-type":"application/json; charset=utf-8","content-disposition":"attachment; filename=\"mini-strike-accounts-"+day+".json\"","content-length":Buffer.byteLength(text),"cache-control":"no-store"});
  return res.end(text);
 }
 if(path==="/admin/restore"&&req.method==="POST"){
  if(!ADMIN_KEY)return send(res,503,{ok:false,error:"Admin page is off. Set ADMIN_KEY on the server first."});
  if(!adminKeyOk(data.key))return send(res,401,{ok:false,error:"Wrong or missing key."});
  const b=data.data||{};
  if(!Array.isArray(b.accounts))return fail(res,"This is not a Mini Strike backup file.");
  let added=0,skipped=0;
  for(const a of b.accounts){
   if(!a||typeof a!=="object"){skipped++;continue;}
   const name=cleanName(a.username), k=key(name);
   if(name.length<3||typeof a.salt!=="string"||typeof a.hash!=="string"||accounts.has(k)){skipped++;continue;}
   accounts.set(k,{username:name,salt:a.salt,hash:a.hash,createdAt:Number(a.createdAt)||Date.now()});
   friends.set(k,new Set()); requests.set(k,[]); added++;
  }
  for(const [name,list] of Object.entries(b.friends||{})){
   const k=key(name); if(!accounts.has(k)||!Array.isArray(list))continue;
   for(const f of list){const fk=key(f); if(accounts.has(fk)&&fk!==k)friends.get(k).add(accounts.get(fk).username);}
  }
  for(const [name,list] of Object.entries(b.requests||{})){
   const k=key(name); if(!accounts.has(k)||!Array.isArray(list))continue;
   const arr=requests.get(k);
   for(const r of list){const from=cleanName(r&&r.fromName); if(from&&accounts.has(key(from))&&!arr.some(x=>key(x.fromName)===key(from)))arr.push({fromName:accounts.get(key(from)).username,createdAt:Number(r.createdAt)||Date.now()});}
  }
  return send(res,200,{ok:true,message:"Restored "+added+" account(s). Skipped "+skipped+" (already here or invalid)."});
 }
 // Admin delete: removes the account, its session(s), friendships, friend requests and room seats. Cannot be undone.
 if(path==="/admin/delete"&&req.method==="POST"){
  if(!ADMIN_KEY)return send(res,503,{ok:false,error:"Admin page is off. Set ADMIN_KEY on the server first."});
  if(!adminKeyOk(data.key))return send(res,401,{ok:false,error:"Wrong or missing key."});
  const k=key(cleanName(data.username)); const acc=accounts.get(k);
  if(!acc)return send(res,404,{ok:false,error:"Account not found."});
  for(const s of [...sessions.values()]) if(key(s.username)===k){ leaveRoom(s); sessions.delete(s.token); }
  for(const [id,r] of rooms){ r.members=r.members.filter(m=>key(m.username)!==k); if(!r.members.length||key(r.host)===k) rooms.delete(id); }
  accounts.delete(k); friends.delete(k); requests.delete(k);
  for(const set of friends.values()) removeFromSet(set, acc.username);
  for(const list of requests.values()) for(let i=list.length-1;i>=0;i--) if(key(list[i].fromName)===k) list.splice(i,1);
  return send(res,200,{ok:true,message:"Deleted "+acc.username+"."});
 }
 if(path==="/api/register"&&req.method==="POST"){
  const username=cleanName(data.username); if(username.length<3)return fail(res,"Username must be 3–16 characters.");
  const password=String(data.password||""); if(password.length<PASSWORD_MIN||password.length>PASSWORD_MAX)return fail(res,"Password must be 6–100 characters.");
  if(accounts.has(key(username)))return fail(res,"That username is already registered. Log in instead.",409);
  const salt=crypto.randomBytes(16).toString("hex");
  accounts.set(key(username),{username,salt,hash:hashPassword(password,salt),createdAt:Date.now()});
  friends.set(key(username),new Set()); requests.set(key(username),[]);
  const token=openSession(username);
  return send(res,200,{ok:true,token,player:playerView(username),room:null});
 }
 if(path==="/api/login"&&req.method==="POST"){
  const acc=accounts.get(key(cleanName(data.username)));
  if(!acc||!checkPassword(acc,String(data.password||"")))return fail(res,"Wrong username or password.",401);
  const token=openSession(acc.username);
  return send(res,200,{ok:true,token,player:playerView(acc.username),room:currentRoom(token)});
 }
 // Logout always succeeds, even when the session is already gone (the server restarted or it expired),
 // so the player can always log out on this device.
 if(path==="/api/logout"&&req.method==="POST"){ const who=sessionFor(req); if(who){ leaveRoom(who); sessions.delete(who.token); } return send(res,200,{ok:true,message:"Logged out."}); }
 const me=sessionFor(req); if(!me)return fail(res,"Log in first.",401);
 if(path==="/api/me"&&req.method==="GET")return send(res,200,{ok:true,player:playerView(me.username),room:currentRoom(me.token)});
 if(path==="/api/players"&&req.method==="GET"){
  const q=String(url.searchParams.get("username")||"").toLowerCase();
  const list=[...accounts.values()].filter(a=>key(a.username)!==key(me.username)&&(!q||key(a.username).includes(q))).slice(0,30).map(a=>playerView(a.username));
  return send(res,200,{ok:true,players:list});
 }
 if(path==="/api/friends"&&req.method==="GET"){
  const fs=[...(friends.get(key(me.username))||[])].map(n=>playerView(n));
  // Stale invites are removed: the room is gone or no longer in the lobby, or the same invite is listed twice.
  const seen=new Set();
  const kept=(requests.get(key(me.username))||[]).filter(x=>{
   if(!x.invite) return true;
   const k=key(x.fromName)+"|"+x.roomId;
   const r=rooms.get(x.roomId);
   if(!r||r.state!=="lobby"||seen.has(k)) return false;
   seen.add(k); return true;
  });
  requests.set(key(me.username), kept);
  return send(res,200,{ok:true,friends:fs,requests:kept});
 }
 if(path==="/api/friends/request"&&req.method==="POST"){
  const acc=accounts.get(key(cleanName(data.username))); if(!acc)return fail(res,"Player not found.");
  if(acc.username===me.username)return fail(res,"You cannot add yourself.");
  if(friends.get(key(me.username)).has(acc.username))return fail(res,"Already friends.");
  const arr=requests.get(key(acc.username)); if(!arr.some(x=>!x.invite&&key(x.fromName)===key(me.username)))arr.push({fromName:me.username,createdAt:Date.now()});
  return send(res,200,{ok:true,message:"Friend request sent."});
 }
 if(path==="/api/friends/respond"&&req.method==="POST"){
  const from=key(cleanName(data.fromName)); const accept=!!data.accept;
  const arr=requests.get(key(me.username))||[]; const idx=arr.findIndex(x=>!x.invite&&key(x.fromName)===from);
  if(idx<0)return fail(res,"Friend request not found.");
  arr.splice(idx,1); requests.set(key(me.username),arr);
  if(accept){const other=accounts.get(from);if(other){friends.get(key(me.username)).add(other.username);friends.get(from).add(me.username);}}
  return send(res,200,{ok:true,message:accept?"Friend added.":"Request rejected."});
 }
 if(path.startsWith("/api/friends/")&&req.method==="DELETE"){
  const name=decodeURIComponent(path.slice("/api/friends/".length));
  removeFromSet(friends.get(key(me.username)),name);
  const acc=accounts.get(key(name)); if(acc)removeFromSet(friends.get(key(acc.username)),me.username);
  return send(res,200,{ok:true});
 }
 if(path==="/api/rooms"&&req.method==="POST"){
  if(getRoomFor(me.token))return fail(res,"Leave your current room first.");
  let id;for(let i=0;i<100;i++){id=String(crypto.randomInt(1000,10000));if(!rooms.has(id))break;}
  if(rooms.has(id))return fail(res,"Could not allocate a room. Try again.",503);
  const r={id,host:me.username,state:"lobby",gameServer:GAME_SERVER_ADDRESS,settings:{...DEFAULT_SETTINGS},members:[{token:me.token,username:me.username,team:"BLUE",ready:false,host:true}]};rooms.set(id,r);
  return send(res,201,{ok:true,room:roomView(r)});
 }
 if(path==="/api/rooms/join"&&req.method==="POST"){
  const id=String(data.id||""); if(!/^\d{4}$/.test(id))return fail(res,"Room ID must be exactly four digits.");
  const r=rooms.get(id);if(!r)return fail(res,"Room ID is invalid or unavailable.",404);
  const rejoin=r.state==="starting"&&!!r.rejoinable&&r.rejoinable.has(me.token);
  if(r.state!=="lobby"&&!rejoin)return fail(res,"Match already started.");
  if(r.members.length>=MAX_PLAYERS)return fail(res,"Room is full (10 players).");
  if(getRoomFor(me.token))return fail(res,"Leave your current room first.");
  if(rejoin)r.rejoinable.delete(me.token);
  r.members.push({token:me.token,username:me.username,team:r.members.filter(x=>x.team==="BLUE").length<=r.members.filter(x=>x.team==="RED").length?"BLUE":"RED",ready:false,host:false});
  return send(res,200,{ok:true,room:roomView(r)});
 }
 const rm=path.match(/^\/api\/rooms\/(\d{4})$/);
 if(rm&&req.method==="GET"){const r=rooms.get(rm[1]);if(!r||!r.members.some(m=>m.token===me.token))return fail(res,"Room not found.",404);return send(res,200,{ok:true,room:roomView(r)});}
 if(path==="/api/rooms/team"&&req.method==="POST"){
  const r=getRoomFor(me.token);if(!r)return fail(res,"You are not in a room.");const m=r.members.find(x=>x.token===me.token);const team=String(data.team||"");
  if(!["BLUE","RED"].includes(team))return fail(res,"Invalid team.");
  if(r.members.filter(x=>x.team===team&&x.token!==me.token).length>=5)return fail(res,"That team is full.");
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
  if(r.members.length<2)return fail(res,"At least two players are required.");
  if(r.members.some(x=>!x.ready))return fail(res,"Everyone must be ready.");
  r.state="starting";return send(res,200,{ok:true,room:roomView(r),message:"Room marked ready to start. A dedicated Godot game server must be configured for gameplay."});
 }
 if(path==="/api/rooms/leave"&&req.method==="POST"){leaveRoom(me);return send(res,200,{ok:true});}
 if(path==="/api/rooms/invite"&&req.method==="POST"){
  const acc=accounts.get(key(cleanName(data.username)));const r=getRoomFor(me.token);
  if(!acc||!r)return fail(res,"Friend or room not found.");
  if(!(friends.get(key(me.username))||new Set()).has(acc.username))return fail(res,"You can invite friends only.");
  requests.get(key(acc.username)).push({fromName:me.username,roomId:r.id,invite:true,createdAt:Date.now()});
  return send(res,200,{ok:true,message:"Room invitation sent."});
 }
 if(path==="/api/rooms/settings"&&req.method==="POST"){
  const r=getRoomFor(me.token);if(!r||r.host!==me.username)return fail(res,"Only the host can change settings.",403);
  if(r.state!=="lobby")return fail(res,"Settings are locked once the match starts.");
  const s=r.settings;
  if(data.mode!==undefined){if(!["bomb","tdm"].includes(data.mode))return fail(res,"Mode must be bomb or tdm.");s.mode=data.mode;}
  if(data.bots!==undefined)s.bots=!!data.bots;
  if(data.team_size!==undefined){const ts=Number(data.team_size);if(!Number.isInteger(ts)||ts<1||ts>5)return fail(res,"Team size must be 1 to 5.");
   if(r.members.filter(x=>x.team==="BLUE").length>ts||r.members.filter(x=>x.team==="RED").length>ts)return fail(res,"Move players off a team first.");s.team_size=ts;}
  if(data.map!==undefined){const mp=Number(data.map);if(!Number.isInteger(mp)||mp<0||mp>MAX_MAP)return fail(res,"Map must be 0 to "+MAX_MAP+".");s.map=mp;}
  // Same choices as the game lobby (lobby.gd _options): rounds, TDM kill limit and bot difficulty.
  if(data.rounds!==undefined){const v=Number(data.rounds);if(![5,8,12].includes(v))return fail(res,"Rounds must be 5, 8 or 12.");s.rounds=v;}
  if(data.kill_limit!==undefined){const v=Number(data.kill_limit);if(![20,30,50].includes(v))return fail(res,"Kill limit must be 20, 30 or 50.");s.kill_limit=v;}
  if(data.difficulty!==undefined){const v=Number(data.difficulty);if(![0,1,2,3].includes(v))return fail(res,"Difficulty must be 0 to 3.");s.difficulty=v;}
  return send(res,200,{ok:true,room:roomView(r)});
 }
 if(path==="/api/rooms/ticket"&&req.method==="POST"){
  const r=getRoomFor(me.token);if(!r)return fail(res,"You are not in a room.");
  if(r.state!=="starting")return fail(res,"The match has not started yet.");
  if(!GAME_TICKET_SECRET||!GAME_SERVER_ADDRESS)return fail(res,"The game server is not configured yet.",503);
  const m=r.members.find(x=>x.token===me.token);
  const ticket=makeTicket({r:r.id,u:me.username,t:m.team,e:Math.floor(Date.now()/1000)+300,s:r.settings});
  return send(res,200,{ok:true,address:GAME_SERVER_ADDRESS,port:GAME_SERVER_PORT,ticket});
 }
 return fail(res,"Unknown endpoint.",404);
}
setInterval(()=>{
 const now=Date.now();
 for(const [t,s] of sessions) if(now-s.lastSeen>SESSION_IDLE_MS) sessions.delete(t);
 for(const [id,r] of rooms){const limit=r.state==="starting"?MATCH_TIMEOUT_MS:LOBBY_TIMEOUT_MS;r.members=r.members.filter(m=>sessions.has(m.token)&&now-sessions.get(m.token).lastSeen<limit);if(!r.members.length)rooms.delete(id);else if(!r.members.some(m=>m.username===r.host)){r.host=r.members[0].username;r.members[0].host=true;}}
},30000).unref();
http.createServer(handler).listen(PORT,"0.0.0.0",()=>console.log(`Mini Strike API listening on ${PORT}`));
