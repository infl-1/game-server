// سيرفر اللعبة: يحسب الصحة والقتلات والوقت. يخدم index.html (اللعبة) ويستقبل اللاعبين عبر WebSocket
const http=require('http'),fs=require('fs'),path=require('path'),crypto=require('crypto'),{WebSocketServer}=require('ws');
const WP={ak:{rpm:600,dmg:34,auto:1},ar:{rpm:650,dmg:28,auto:1},smg:{rpm:900,dmg:20,auto:1},snp:{rpm:45,dmg:100,auto:0},r1:{rpm:780,dmg:23,auto:1},r2:{rpm:560,dmg:36,auto:1}};
const WM={ak:{mag:30,rl:2.4},ar:{mag:30,rl:2},smg:{mag:35,rl:1.8},snp:{mag:5,rl:2.6},r1:{mag:30,rl:1.9},r2:{mag:30,rl:2.4}};
const IDX=path.join(__dirname,'index.html');
const srv=http.createServer((q,r)=>{
  if(q.url==='/healthz'){r.end('ok');return}
  if(q.url.split('?')[0]==='/ice'){   // سيرفرات الاتصال الصوتي: STUN + (اختياري) TURN من متغيرات البيئة TURN_URLS / TURN_USER / TURN_PASS
    const l=[{urls:'stun:stun.l.google.com:19302'},{urls:'stun:stun1.l.google.com:19302'}],u=(process.env.TURN_URLS||'').split(',').map(x=>x.trim()).filter(Boolean);
    if(u.length&&process.env.TURN_USER)l.push({urls:u,username:process.env.TURN_USER,credential:process.env.TURN_PASS||''});
    r.writeHead(200,{'content-type':'application/json','access-control-allow-origin':'*','cache-control':'no-store'});r.end(JSON.stringify(l));return}
  fs.readFile(IDX,(e,d)=>{if(e){r.writeHead(404);return r.end('index.html missing')}
    r.writeHead(200,{'content-type':'text/html; charset=utf-8','cache-control':'no-cache'});r.end(d)})});
const wss=new WebSocketServer({server:srv,maxPayload:8192});
const rooms=new Map();let nid=1;
const cleanN=s=>String(s||'').replace(/[<>&"']/g,'').trim().slice(0,12);
const SKINS=['Swat','Worker','Farmer'];
const cleanS=k=>SKINS.includes(k)?k:'';   // سكن مسموح فقط (القائمة نفسها بالعميل skin_data.gd)
const cleanA=a=>Number.isInteger(a)&&a>=0&&a<12?a:0;
const cleanG=g=>typeof g==='string'&&g.length<=6000&&/^data:image\/jpeg;base64,[A-Za-z0-9+\/=]+$/.test(g)?g:'';
const MAXP=8,PER=MAXP/2;   // 4 فوق + 4 تحت: الصف الأول فريق 0 والثاني فريق 1
function pickSlot(R){const used=new Set(R.pl.map(x=>x.s)),row=r=>{for(let i=r*PER;i<(r+1)*PER;i++)if(!used.has(i))return i;return -1};
  if(R.teams){const c0=R.pl.filter(x=>x.s<PER).length,f=c0<=R.pl.length-c0?0:1,s=row(f);return s>=0?s:row(1-f)}
  const s=row(0);return s>=0?s:row(1)}
// p.rd = مستعد في الغرفة | p.im = داخل الجولة الشغالة | p.pm = شارك في الجولة (للنتائج)
const send=(p,m)=>{if(p.ws.readyState===1)p.ws.send(JSON.stringify(m))};
const bcast=(R,m,ex)=>R.pl.forEach(p=>p!==ex&&send(p,m));          // كل اللي في الغرفة
const bm=(R,m,ex)=>R.pl.forEach(p=>p.im&&p!==ex&&send(p,m));        // بس اللي داخل القيم
const act=R=>R.pl.filter(x=>x.im);
const info=R=>R.pl.map(p=>({id:p.id,n:p.n,t:p.t,s:p.s,r:p.rd?1:0,a:p.a|0,g:p.g||'',sk:p.sk||''}));
// ===== تخزين إحصائيات اللاعبين: Upstash Redis المجاني (لو UPSTASH_REDIS_REST_URL و UPSTASH_REDIS_REST_TOKEN موجودين) وإلا ملف JSON: قتلات / موتات / جولات / فوز، مربوطة بمعرّف سري ينشئه الجهاز ويرسله uid
// المفتاح المحفوظ هو sha256(uid) فلو تسرّب الملف ما ينكشف المعرّف نفسه. على Render المجاني الملفات تضيع مع كل نشر،
// فاربط قرص دائم وحط مساره في DATA_DIR (مثلاً /var/data)
const DATA_DIR=process.env.DATA_DIR||path.join(__dirname,'data'),DB_FILE=path.join(DATA_DIR,'players.json'),MAXDB=5000;
const RURL=(process.env.UPSTASH_REDIS_REST_URL||'').replace(/\/$/,''),RTOK=process.env.UPSTASH_REDIS_REST_TOKEN||'',REMOTE=!!(RURL&&RTOK);
async function rcmd(a){const r=await fetch(RURL,{method:'POST',headers:{authorization:'Bearer '+RTOK,'content-type':'application/json'},body:JSON.stringify(a),signal:AbortSignal.timeout(5000)});
  if(!r.ok)throw new Error('redis '+r.status);const j=await r.json();if(j.error)throw new Error(j.error);return j.result}
const retry=new Set();   // سجلات فشل حفظها (انقطاع مؤقت): نعيد المحاولة كل 30 ثانية
function rsave(k){retry.delete(k);const r=DB[k];if(!r)return;rcmd(['SET','p:'+k,JSON.stringify(r)]).catch(e=>{console.error('redis save',e.message);retry.add(k)})}
setInterval(()=>{for(const k of[...retry])rsave(k)},30000).unref();
// تحميل سجل اللاعب من Redis عند دخوله (لو فشل التحميل ما نكتب فوق سجله القديم)
async function loadRec(p){if(!REMOTE||!p.uk||DB[p.uk])return;
  try{const v=await rcmd(['GET','p:'+p.uk]);if(DB[p.uk])return;let o=null;try{o=v?JSON.parse(v):null}catch(e){}
    DB[p.uk]=o&&typeof o==='object'?o:{n:'',k:0,d:0,r:0,w:0,t:Date.now()}}
  catch(e){console.error('redis load',e.message)}}
let DB={};if(!REMOTE)try{DB=JSON.parse(fs.readFileSync(DB_FILE,'utf8'))}catch(e){}
if(!DB||typeof DB!=='object'||Array.isArray(DB))DB={};
let dirty=0,saveT=null;
function flush(){if(!dirty)return;dirty=0;
  try{fs.mkdirSync(DATA_DIR,{recursive:true});const tmp=DB_FILE+'.tmp';fs.writeFileSync(tmp,JSON.stringify(DB));fs.renameSync(tmp,DB_FILE)}   // كتابة ملف مؤقت ثم استبدال: ما يتخرب الملف لو انقطع التيار
  catch(e){console.error('save failed',e.message);dirty=1}}
function touchDB(){dirty=1;if(!saveT)saveT=setTimeout(()=>{saveT=null;flush()},3000)}
for(const sg of['SIGTERM','SIGINT'])process.on(sg,()=>{flush();process.exit(0)});
const cleanU=u=>typeof u==='string'&&/^[a-f0-9]{32}$/.test(u)?crypto.createHash('sha256').update(u).digest('hex').slice(0,32):'';
function rec(p){if(!p.uk)return null;let r=DB[p.uk];
  if(!r){if(REMOTE)return null;   // مع Redis ما ننشئ سجل جديد هنا (ينشأ بعد التحميل) حتى لا نكتب فوق القديم
    const ks=Object.keys(DB);
    if(ks.length>=MAXDB){let o=ks[0];for(const k of ks)if(DB[k].t<DB[o].t)o=k;delete DB[o]}   // ممتلئ: نحذف الأقدم نشاطاً
    r=DB[p.uk]={n:'',k:0,d:0,r:0,w:0,t:Date.now()}}
  return r}
const stat=p=>{if(!p.uk)return null;const r=DB[p.uk];return r?{k:r.k,d:r.d,r:r.r,w:r.w}:{k:0,d:0,r:0,w:0}};
const sendStats=p=>{const s=stat(p);if(s)send(p,{t:'stats',s})};
function addRound(p,win){const r=rec(p);if(!r)return;r.n=p.n;
  r.k=Math.min(1e9,r.k+(p.k|0));r.d=Math.min(1e9,r.d+(p.d|0));r.r=Math.min(1e9,r.r+1);if(win)r.w=Math.min(1e9,r.w+1);r.t=Date.now();if(REMOTE)rsave(p.uk);else touchDB()}
// نهاية جولة: لازم لاعبين اثنين أو أكثر. الفوز = أعلى فريق بالقتلات (فريقين) أو أعلى لاعب منفرد (فردي)، والتعادل بدون فائز
function recordRound(R,list){if(list.length<2)return;const win=new Set();
  if(R.teams){const s=[0,0];list.forEach(p=>{s[p.t]+=p.k|0});if(s[0]!==s[1]){const wt=s[0]>s[1]?0:1;list.forEach(p=>{if(p.t===wt)win.add(p)})}}
  else{const mx=Math.max(...list.map(p=>p.k|0)),top=list.filter(p=>(p.k|0)===mx);if(mx>0&&top.length===1)win.add(top[0])}
  list.forEach(p=>{addRound(p,win.has(p));sendStats(p)})}
const lobby=R=>bcast(R,{t:'lobby',pl:info(R),teams:R.teams,host:R.pl[0].id,code:R.code,map:R.map,tm:R.tm,on:R.on});
const hpNow=(p,t)=>Math.min(100,p.hp+25*Math.max(0,(t-p.ld-5000)/1000));
function endRound(R){if(!R.on)return;R.on=0;clearTimeout(R.timer);
  recordRound(R,R.pl.filter(p=>p.pm));
  const m={t:'end',teams:R.teams,rows:R.pl.filter(p=>p.pm).map(p=>({id:p.id,n:p.n,t:p.t,k:p.k,d:p.d,a:p.a|0,g:p.g||''}))};
  R.pl.forEach(p=>{if(p.im)send(p,m);p.im=0;p.pm=0;p.rd=0});   // الكل يرجع للغرفة وكل واحد لازم يستعد من جديد
  lobby(R)}
// لاعب طلع من الجولة (خروج للغرفة أو انقطع): نبلّغ اللي داخل القيم، وإذا ما بقي إلا واحد تنتهي بعد 3 ثواني
function out(R,p){if(!R.on||!p.im)return;p.im=0;p.rd=0;
  const rem=act(R).length,last=rem<2?1:0;
  bm(R,{t:'left',id:p.id,n:p.n,rem,last});
  if(last){const t0=R.t0;setTimeout(()=>{if(R.on&&R.t0===t0&&act(R).length<2)endRound(R)},3000)}}
function leave(p){const R=p.R;if(!R)return;if(R.on&&p.pm){addRound(p,false);p.pm=0}out(R,p);p.R=null;R.pl=R.pl.filter(x=>x!==p);
  if(!R.pl.length){clearTimeout(R.timer);R.on=0;rooms.delete(R.code);return}
  lobby(R)}
function handle(p,m){
  const now=Date.now(),R=p.R;
  if(m.t==='pg'){send(p,{t:'pg',c:m.c});return}
  if(m.t==='join'){
    if(R)return;p.n=cleanN(m.n)||'لاعب';p.a=cleanA(m.a);p.g=cleanG(m.g);p.sk=cleanS(m.sk);p.uk=cleanU(m.uid);
    let T;
    if(m.code){T=rooms.get(String(m.code));if(!T)return send(p,{t:'err',m:'الغرفة غير موجودة'});
      if(T.pl.length>=MAXP||T.on)return send(p,{t:'err',m:'الغرفة ممتلئة أو بدأت اللعب'})}
    else{let c;do{c=String(1000+Math.floor(Math.random()*9000))}while(rooms.has(c));
      T={code:c,pl:[],teams:1,map:'train',on:0,tm:120,timer:null,t0:0};rooms.set(c,T)}
    p.s=pickSlot(T);p.t=p.s<PER?0:1;p.rd=0;p.im=0;p.pm=0;p.R=T;T.pl.push(p);
    send(p,{t:'joined',id:p.id});lobby(T);
    if(REMOTE)loadRec(p).then(()=>{if(p.R)sendStats(p)});else sendStats(p);return}
  if(!R)return;
  // تغيير الصورة أو الاسم (يتحدث عند الكل في الغرفة)
  if(m.t==='rtc'){if(!m.to||!m.d||typeof m.d!=='object')return;const tg=R.pl.find(x=>x.id===m.to);if(tg&&tg!==p)send(tg,{t:'rtc',from:p.id,d:m.d});return}
  if(m.t==='av'){p.a=cleanA(m.a);p.g=cleanG(m.g);if(!R.on)lobby(R);return}
  if(m.t==='sk'){p.sk=cleanS(m.sk);if(!R.on)lobby(R);return}   // تغيير السكن (يظهر عند الباقين بالجولة الجاية)
  if(m.t==='nm'){const n=cleanN(m.n);if(n){p.n=n;if(!R.on)lobby(R)}return}
  // ينتقل لمربع فاضي (والصف يحدد الفريق)
  if(m.t==='slot'&&!R.on){if(!Number.isInteger(m.s)||m.s<0||m.s>=MAXP||R.pl.some(x=>x.s===m.s))return;p.s=m.s;p.t=m.s<PER?0:1;lobby(R);return}
  // الليدر يطرد لاعب (مو نفسه) إذا هو مو داخل جولة شغالة
  if(m.t==='kick'&&R.pl[0]===p){const tg=R.pl.find(x=>x.id===m.id);if(!tg||tg===p||(R.on&&tg.im))return;send(tg,{t:'kicked'});leave(tg);try{tg.ws.close()}catch(e){}return}
  if(m.t==='mode'&&!R.on&&R.pl[0]===p){R.teams^=1;lobby(R);return}
  if(m.t==='ready'&&!R.on&&R.pl[0]!==p){p.rd=p.rd?0:1;lobby(R);return}
  if(m.t==='cfg'&&!R.on&&R.pl[0]===p){
    if(/^\w{1,12}$/.test(m.map))R.map=m.map;
    if(+m.tm)R.tm=Math.max(30,Math.min(600,+m.tm));
    lobby(R);return}
  // خروج من القيم الشغال إلى الغرفة (يبقى في الغرفة)
  if(m.t==='quit'){if(R.on&&p.im){out(R,p);lobby(R)}return}
  if(m.t==='go'&&R.pl[0]===p&&!R.on){
    if(R.pl.length<2)return send(p,{t:'warn',m:'تحتاج لاعبين اثنين على الأقل'});
    if(R.pl.some(x=>x!==p&&!x.rd))return send(p,{t:'warn',m:'لازم كل اللاعبين يضغطون مستعد'});
    if(R.teams&&!(R.pl.some(x=>x.s<PER)&&R.pl.some(x=>x.s>=PER)))return send(p,{t:'warn',m:'لازم يكون لاعب واحد على الأقل بكل فريق'});
    if(/^\w{1,12}$/.test(m.map))R.map=m.map;
    R.tm=Math.max(30,Math.min(600,+m.tm||R.tm||120));R.on=1;R.t0=now;
    R.pl.forEach(x=>{x.hp=100;x.ld=0;x.al=1;x.k=0;x.d=0;x.free=1;x.lh=0;x.im=1;x.pm=1;x.rd=0;x.am={};x.cr=0;x.rlw=0;x.mv=[]});
    bcast(R,{t:'start',map:R.map,tm:R.tm,teams:R.teams,pl:info(R)});
    R.timer=setTimeout(()=>endRound(R),R.tm*1000);return}
  if(!R.on||!p.im)return;
  if(m.t==='s'&&p.al){
    let{x,z,yw,pt,st}=m;if(![x,z,yw,pt].every(Number.isFinite))return;
    const y=Number.isFinite(m.y)?Math.max(0,Math.min(30,m.y)):0;
    let fix=0;
    if(!p.free){
      // دلو سرعة: أقصى سرعة في اللعبة 6.3 م/ث، نسمح بـ7.6 مع تجميع حتى 4 متر (للتأخير). أي زيادة تتقصّ وتتراكم كمخالفة
      const dt=Math.min((now-p.ls)/1000,1);p.tk=Math.min(4,(p.tk==null?4:p.tk)+dt*7.6);
      p.vio=Math.max(0,(p.vio||0)-dt*1.5);
      let d=Math.hypot(x-p.x,z-p.z);
      if(d>p.tk){const k=p.tk/d;p.vio+=d-p.tk;x=p.x+(x-p.x)*k;z=p.z+(z-p.z)*k;d=p.tk}
      p.tk-=d;
      if(p.vio>3&&now-(p.fixT||0)>400){fix=1;p.vio=0;p.fixT=now}
    }else p.tk=4;
    p.free=0;p.x=x;p.z=z;p.y=y;p.ls=now;
    const hs=p.hist||(p.hist=[]);hs.push({t:now,x,z});while(hs.length>2&&now-hs[0].t>1200)hs.shift();
    if(fix)send(p,{t:'fix',x:+x.toFixed(2),z:+z.toFixed(2)});   // يرجّع الغشاش لمكانه الحقيقي
    bm(R,{t:'s',id:p.id,x:+x.toFixed(2),z:+z.toFixed(2),y:+y.toFixed(2),yw,pt,st:st|0},p);return}
  // أصوات اللاعب (طلقة/قفز/نزول/تعبئة): السيرفر يمرّرها للباقي بمكانه الحقيقي المعروف عنده
  if(m.t==='fx'&&p.al){
    if(!{shot:1,jump:1,land:1,reload:1}[m.k])return;
    if(m.k==='shot'||m.k==='reload'){const w=WM[m.w]?m.w:'ar',Wm=WM[w],am=p.am||(p.am={});
      if(m.k==='reload'){if(!p.rlw||now>=p.rlt){p.rlw=w;p.rlt=now+Wm.rl*850}}
      else{if(p.rlw&&now>=p.rlt){am[p.rlw]=WM[p.rlw].mag;p.rlw=0}
        const left=am[w]==null?Wm.mag:am[w];
        if(!(p.rlw===w&&now<p.rlt)&&left>0){am[w]=left-1;p.cr=Math.min(10,(p.cr||0)+1)}}}
    const w=WP[m.w]?m.w:'ar',gap=m.k==='shot'?60000/WP[w].rpm*.5:120;
    p.fxl=p.fxl||{};if(now-(p.fxl[m.k]||0)<gap)return;p.fxl[m.k]=now;
    bm(R,{t:'fx',id:p.id,k:m.k,w,x:+p.x.toFixed(2),z:+p.z.toFixed(2),y:+(p.y||0).toFixed(2)},p);return}
  if(m.t==='hit'&&p.al){
    const tg=R.pl.find(x=>x.id===m.id);if(!tg||tg===p||!tg.al||!tg.im)return;
    if(R.teams&&tg.t===p.t)return;
    const W=WP[m.w]||WP.ar;if(now-p.lh<60000/W.rpm*.7)return;
    // تعويض التأخير: نرجّع مكان الهدف للوقت اللي كان الرامي يشوفه (بنق + تأخير العرض)
    const lt=Math.max(0,Math.min(500,+m.lt||0)),T=now-lt,hs=tg.hist||[];let gx=tg.x,gz=tg.z;
    if(hs.length){if(T<=hs[0].t){gx=hs[0].x;gz=hs[0].z}else for(let i=hs.length-1;i>=0;i--){if(hs[i].t<=T){const a=hs[i],b=hs[i+1];if(b){const f=(T-a.t)/Math.max(1,b.t-a.t);gx=a.x+(b.x-a.x)*f;gz=a.z+(b.z-a.z)*f}else{gx=a.x;gz=a.z}break}}}
    // نرفض لو اللي ادّعاه العميل عن مكان الهدف بعيد عن مكانه الحقيقي وقتها
    if(Number.isFinite(m.tx)&&Number.isFinite(m.tz)&&Math.hypot(m.tx-gx,m.tz-gz)>3)return;
    const dist=Math.hypot(gx-p.x,gz-p.z);if(dist>150)return;
    if(![m.hx,m.hy,m.hz,m.sx,m.sz].every(Number.isFinite))return;                 // لازم نقطة الإصابة ومكان الرامي
    if(Math.hypot(m.sx-p.x,m.sz-p.z)>5)return;                                       // مكان الرامي غير منطقي
    if(Math.hypot(m.hx-gx,m.hz-gz)>1.8)return;                                       // نقطة الإصابة لازم تكون على الهدف
    const ty=tg.y||0;if(m.hy<ty-.4||m.hy>ty+2.4)return;                              // ارتفاعها ضمن جسمه
    if(m.head&&m.hy<ty+.6)return;                                                    // الرأس ما يكون عند القدم
    if((p.cr||0)<=0)return;p.cr--;                                                   // كل إصابة لازم لها طلقة (ذخيرة/تعبئة محسوبة)
    p.lh=now;const hd=m.head?1:0,
      dmg=W.dmg*(W.auto?Math.max(.6,1-Math.max(0,dist-35)/120):1)*(hd?2:1);
    tg.hp=hpNow(tg,now)-dmg;tg.ld=now;
    if(tg.hp<=0){tg.hp=0;tg.al=0;p.k++;tg.d++;
      send(tg,{t:'hp',hp:0});send(p,{t:'hm',head:hd,kill:1});bm(R,{t:'die',id:tg.id,by:p.id});
      setTimeout(()=>{if(tg.R===R&&R.on&&tg.im){tg.al=1;tg.hp=100;tg.ld=0;tg.free=1;tg.am={};tg.cr=0;tg.rlw=0;tg.mv=[]}},3000)}
    else{send(tg,{t:'hp',hp:Math.round(tg.hp)});send(p,{t:'hm',head:hd,kill:0})}}
}
wss.on('connection',ws=>{
  const p={id:'p'+nid++,ws,n:'لاعب',t:0,x:0,z:-300,hp:100,ld:0,al:1,k:0,d:0,lh:0,ls:Date.now(),free:1,R:null,mc:0,live:1,rd:0,im:0,pm:0};
  ws.on('pong',()=>{p.live=1});
  ws.on('message',raw=>{if(++p.mc>200)return;let m;try{m=JSON.parse(raw)}catch(e){return}if(m&&typeof m==='object')handle(p,m)});
  ws.on('close',()=>leave(p));ws.on('error',()=>{});
});
setInterval(()=>wss.clients.forEach(ws=>{}),1e9).unref();
setInterval(()=>{for(const R of rooms.values())R.pl.forEach(p=>p.mc=0)},1000);
setInterval(()=>wss.clients.forEach(ws=>{if(ws.dead){return ws.terminate()}ws.dead=1;ws.once('pong',()=>{ws.dead=0});try{ws.ping()}catch(e){}}),30000);
srv.listen(process.env.PORT||3000,'0.0.0.0',()=>console.log('up'));
