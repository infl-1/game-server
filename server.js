// سيرفر اللعبة: يحسب الصحة والقتلات والوقت. يخدم index.html (اللعبة) ويستقبل اللاعبين عبر WebSocket
const http=require('http'),fs=require('fs'),path=require('path'),crypto=require('crypto'),{WebSocketServer}=require('ws');
// أسلحة واقعية: كل سلاح له ضرر ومدى ومعدل إطلاق وتعبئة مختلفة (مطابقة لـ weapons.gd)
// dmg ضرر الصدر | r0 أول مسافة يبدأ عندها نقص الضرر | r1 المسافة اللي يوصل عندها لأقل ضرر | mn نسبة الضرر المتبقية عند r1 وما بعدها
// hs مضاعف الرأس | lm مضاعف اليد والرجل | البطن 0.92 لكل الأسلحة
const WP={
  ak:  {rpm:600,dmg:38,auto:1,r0:25, r1:70, mn:.68,hs:2,  lm:.75},
  ar:  {rpm:700,dmg:30,auto:1,r0:35, r1:95, mn:.72,hs:2,  lm:.78},
  smg: {rpm:900,dmg:25,auto:1,r0:15, r1:48, mn:.5,hs:2,lm:.82},
  snp: {rpm:45, dmg:110,auto:0,r0:400,r1:400,mn:1,  hs:3,  lm:.95},
  r1:  {rpm:780,dmg:28,auto:1,r0:18, r1:55, mn:.55, hs:1.9,lm:.8},
  r2:  {rpm:520,dmg:44,auto:1,r0:28, r1:75, mn:.66,hs:2,  lm:.72},
  ak74:{rpm:650,dmg:33,auto:1,r0:30, r1:80, mn:.7, hs:2,  lm:.76},
  // رشاش M249 (فئة الخلاطات): مطابق لـ weapons.gd — ضرر 27، 760 طلقة/د، مخزن 100، ضعيف شوي بعد 32م
  m249:{rpm:760,dmg:27,auto:1,r0:32, r1:95, mn:.66,hs:2,  lm:.78},
  // شوتقن بينيلي M4 (فئة الشداقن): مطابق لـ weapons.gd — pel خرطوش بالطلقة وdmg ضرر الخرطوشة الوحدة (112 كامل بالصدر عن قرب)، نصف آلي
  benelli:{rpm:150,dmg:16.1,auto:0,r0:7.7, r1:33, mn:.15,hs:1.5,lm:.8,pel:8},
  // شوتقن ريمنغتون M31 مضخة (فئة الشداقن): مطابق لـ weapons.gd (DEF.remington) — pel=9 خرطوشات، dmg=14 للخرطوشة (126 كامل بالصدر عن قرب)، نصف آلي ببطء (75/د، المضخة بين كل طلقتين)
  remington:{rpm:75,dmg:16.1,auto:0,r0:7.7, r1:35.2, mn:.15,hs:1.5,lm:.8,pel:9},
  // بندقية موسين ناجانت M91/30 (السنايبرات): مطابقة لـ weapons.gd — كانت ناقصة من السيرفر فتنحسب كهجومي (إصلاح). ضرر 105: الصدر والرأس يقتلون بطلقة، والرجل/اليد بطلقتين (السنايبر 110 يقتل بالرجل)
  mosin:{rpm:57, dmg:105,auto:0,r0:450,r1:450,mn:1,  hs:3,  lm:.95},
  m200:{rpm:40, dmg:130,auto:0,r0:500,r1:500,mn:1,  hs:3,  lm:.9},
  // مسدس ماغنم ٣٥٧ (الخانة الخفيفة): مطابق لـ weapons.gd — ضرر 55 (طلقتين بالجسم تقتل) ويضعف بعد 22م
  magnum:{rpm:150,dmg:55,auto:1,r0:22,r1:65,mn:.55,hs:2,lm:.8},
  // مسدس فارياغ MP-450 (الخانة الخفيفة): مطابق لـ weapons.gd — ضرر 25 (٤ طلقات بالجسم)، سريع، يضعف بعد 14م
  varyag:{rpm:330,dmg:25,auto:1,r0:14,r1:45,mn:.45,hs:2,lm:.8},
  // آر بي جي ٧ (الخانة الخفيفة، قسم المقذوفات): صاروخ مو رصاصة — ما يمر بـ 'hit'. يطلع برسالة rk وينفجر برسالة rb (انظر RK تحت). dmg = إصابة مباشرة
  rpg:{rpm:40,dmg:300,auto:0,r0:999,r1:1000,mn:1,hs:1,lm:1,rocket:1},
  // الخانة الخفيفة (قريبة المدى): كل طعنة ضرر ثابت 100 بدون نقص مسافة أو منطقة جسم، والهجمة = طعنتان ورا بعض. reach = أقصى مدى بالمتر
  knife:{rpm:200,dmg:100,auto:1,r0:999,r1:1000,mn:1,hs:1,lm:1,melee:1,reach:1.7},
  spear:{rpm:200,dmg:100,auto:1,r0:999,r1:1000,mn:1,hs:1,lm:1,melee:1,reach:2.7}};
const WM={ak:{mag:30,rl:2.5},ar:{mag:30,rl:2},smg:{mag:35,rl:1.8},snp:{mag:5,rl:2.8},r1:{mag:30,rl:1.9},r2:{mag:30,rl:2.6},ak74:{mag:30,rl:2.1},m249:{mag:100,rl:5.2},benelli:{mag:7,rl:3.4},remington:{mag:6,rl:4.2},mosin:{mag:5,rl:2.6},m200:{mag:7,rl:3.4},magnum:{mag:6,rl:2.8},varyag:{mag:17,rl:1.7},rpg:{mag:1,rl:3.8},knife:{mag:9999,rl:0},spear:{mag:9999,rl:0}};
// مناطق الجسم: 1 صدر، 2 رأس، 3 بطن، 4 يد (أو السلاح)، 5 رجل
const BELLY=.92;
const rangeK=(W,d)=>d<=W.r0?1:1+(W.mn-1)*Math.min(1,(d-W.r0)/Math.max(1,W.r1-W.r0));
const zoneK=(W,z)=>W.melee?1:z===2?W.hs:z===3?BELLY:(z===4||z===5)?W.lm:1;
// القنابل (مطابقة لـ grenade_models.gd): frag هجومية بمناطق: حتى 3م ضرر 100، حتى 5.5م ضرر 80، أبعد من كذا ما تأثر
// mine لغم: يلتصق ويفجّره صاحبه لما يقترب عدو (العميل يقرر)، ضرر ثابت 115 ضمن 4م، أقل وقت قبل التفجير = وقت التسليح، يعيش life
// conc ارتجاجية (تبطيء/تشويش حتى 6 ثواني ضمن 10م) | smoke دخان (تأثيره بصري عند العملاء + يحجب نظر البوتات، السيرفر بس يمرّره). مخزون كل واحدة 1 لكل حياة
const GR={frag:{fuse:3000,r:5.5,spd:16,tiers:[[3,100],[5.5,80]]},mine:{arm:1200,life:90000,r:4,spd:9,dmg:115},conc:{fuse:1800,r:10,spd:16,dur:6},smoke:{fuse:1600,r:7.5,spd:16},
  // step128: incend حارقة تلتصق بالسطح وتحرق ضمن كرة نصف قطرها r | molotov تنكسر عند الارتطام وبقعة نار على الأرض | الاثنتين تنفجران عند الارتطام (arm = أقل وقت)
  // fuse هنا = أطول زمن طيران فقط. النار: dps ضرر بالثانية لمدة dur مللي ثانية (يُحسب كل 0.5ث من رسائل gf للرامي). flash ضوئية: تعمّي وتصمّ dur ثواني ضمن r (تتناقص مع المسافة)
  incend:{arm:100,fuse:6000,r:2.6,spd:16,dur:4000,dps:11.7,fire:'sphere'},molotov:{arm:100,fuse:6000,r:3.6,spd:14,dur:6000,dps:11.7,fire:'floor'},flash:{fuse:1600,r:16,spd:16,dur:5.5}};   // spd = سرعة الرمي في اللعبة (grenades.gd THROW_SPEED / speed) — السيرفر يقبل لين هذي + دفعة الرفع 2.2 + هامش
// أقصى مسافة أفقية تقدر قنبلة تقطعها: طيران حر بلا جدران لين الأرض (أبعد ما يكون) + تدحرج بعد الهبوط + هامش (تأخير الشبكة 0.3ث + الارتدادات/الجاذبية تقصّر دايماً)
function grReach(g,G,el){
  if(G.life)return g.Lf*1.05+2.5;                               // اللغم يلصق بأول سطح: ما يزيد عن طيرانه الحر
  return g.Lf*1.05+.35*g.vh+2.5}                                // قنبلة: طيرانها الحر + قفزة وتدحرج قصير بعد الهبوط (الاحتكاك يوقفها بسرعة)
// صاروخ الآر بي جي (مطابق لـ rockets.gd): ينطلق 22م/ث ويتسارع لين 58م/ث بعد 0.8ث، عمره الأقصى 7ث. انفجاره: حتى 2.5م ضرر 300، حتى 5م ضرر 140، حتى 7.5م ضرر 60
const RK={spd:58,life:7000,r:7.5,tiers:[[2.5,300],[5,140],[7.5,60]]};
const DIRECT_HIT=15;   // ضرر اصطدام القنبلة بجسم (الانفجار له ضرره الخاص بـ GR)
// نقاط: كل قتلة (بوت ما فيه أونلاين، فقط لاعبين) = 100، والبيرك grit يزيدها 25. تتجمع بالجولة (p.pts) وتنحفظ مع الإحصائيات (pt) عند نهاية الجولة
const KILL_PTS=100,GRIT_PTS=25,killPts=p=>KILL_PTS+(p.pkl&&p.pkl.b==='grit'?GRIT_PTS:0);
const grStart=p=>{const t=p.pkl&&p.pkl.r==='tactician'?2:1;return{frag:1,conc:t,mine:1,smoke:t,incend:1,molotov:1,flash:t}};   // خبير تكتيكي: المعدات التكتيكية (ارتجاجية/دخان/ضوئية) 2 بدل 1
const grReset=p=>{p.gi=p.R&&p.R.gg?{}:grStart(p);p.gl={};send(p,{t:'gi'})};
// موت اللاعب أو خروجه: ألغامه تختفي عند الكل (وما تنفجر)
const grClear=(R,p)=>{if(!p.gl)return;let any=0;for(const k of Object.keys(p.gl)){const g=p.gl[k];if(g.k==='mine'&&!g.done){g.done=1;any=1}}if(any)bm(R,{t:'gd',id:p.id},p)};
// ===== طور "لعبة الأسلحة" (gun game): فردي (كل لاعب لنفسه). كل قتلة تنقلك للسلاح التالي بالسلم، وقتلة بالسكين (آخر درجة) = فوز
// السيرفر يحدد سلاح اللاعب (p.wlk) فما يقدر يطلق بسلاح ثاني. القنابل مقفولة. عدّل ترتيب السلم من هنا (آخر واحد لازم يكون knife)
// الترتيب: رشاشات خفيفة > هجومية > ثقيلة (ak, r2, m249) > سنايبرات > شداقن > مسدسات > آر بي جي > سكاكين (كل أسلحة اللعبة 17)
const GG=['smg','ar','ak74','r1','ak','r2','m249','snp','m200','mosin','benelli','remington','magnum','varyag','rpg','spear','knife'];
function ggKill(R,p){if(!R.gg||!R.on||!p.im)return;
  if((p.lv|0)>=GG.length-1){R.ggw=p;endRound(R);return}   // قتلها بالسكين: فاز
  p.lv=(p.lv|0)+1;p.wlk=[GG[p.lv]];p.am={};p.rlw=0;p.cr=0;
  send(p,{t:'gw',w:GG[p.lv],lv:p.lv,n:GG.length});bm(R,{t:'gl',id:p.id,lv:p.lv},p)}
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
// المهارات (البيركات): 3 ألوان، بيرك واحد بس لكل لون (b أزرق | g أخضر | r أحمر). السيرفر يقبل بس الأسماء اللي بهذا الجدول (مطابق لـ perk_data.gd)،
// وتتجمّد وقت بداية الجولة (p.pkl): ما أحد يقدر يزيد بيرك ثاني ولا يبدّل بيرك وسط الجولة. الباقي يشوف بيركك من info() فيطبّق تأثيره (الصمت المطبق: صوت الخطوات)
const PERKS={b:['quiet','mask','grit'],g:['tracker','reckless','vulture','ghost','cold','scramble','quickfix','charged'],r:['sneak','recover','vest','brave','slide','tactician','martyr','lungs']};   // الجدد: ghost/cold/scramble/charged/brave/slide/martyr/lungs تأثيرهم عند العميل | quickfix إسعاف سريع (vulture() تحت) | tactician خبير تكتيكي (grStart: قطعة تكتيكية زيادة)   // mask القناع التكتيكي (تأثيره عند اللاعب نفسه) | grit العزيمة: +25 نقطة لكل قتلة (killPts) | r: sneak المتسلل (سرعة +12% عند العميل فقط) | recover تعافٍ سريع (hpNow: تعافي +40%) | vest السترة الواقية (nade: -40% ضرر المتفجرات والنار)
const cleanPk=o=>{const r={b:'',g:'',r:''};if(o&&typeof o==='object')for(const c of['b','g','r'])if(typeof o[c]==='string'&&PERKS[c].includes(o[c]))r[c]=o[c];return r};
// ===== تقوية ضد الغش =====
// 1) تجهيز الأسلحة: العميل يرسل wl (قائمة أسماء) عند الانضمام أو بالغرفة، وتتجمّد عند go مثل البيركات (p.wlk). hit/rk تُرفض لسلاح مو بالتجهيز.
//    STRICT_LOADOUT=1 يرفض أي لاعب ما أرسل تجهيزه (شغّله بعد ما يتحدث العميل لإرسال wl)
const STRICT_LOADOUT=process.env.STRICT_LOADOUT==='1';
const cleanWl=a=>{if(!Array.isArray(a))return null;const r=[];for(const w of a.slice(0,6))if(typeof w==='string'&&WP[w]&&!r.includes(w))r.push(w);return r};
const wOK=(p,w)=>p.wlk&&p.wlk.length?p.wlk.includes(w):!STRICT_LOADOUT;
// 2) الرأس: أقل ارتفاع لنقطة الإصابة فوق قدم الهدف (الواقف طوله ~1.8م). أقل منه تنحسب صدر. عدّله حسب حجم اللاعب بالعميل
const HEAD_Y=1.45;
// 2ب) وضعية الهدف (st من رسالة s، مطابق لـ player.gd: 0 واقف | 1 جالس | 2 منبطح). صناديق الإصابة عند العميل ملصوقة بالعظام (bot.gd) فتتبع الوضعية:
//    واقف: الرأس 1.64 الصدر 1.29 البطن 0.99 | جالس: الحوض ينزل 0.38 (bot_skin.gd CROUCH_DROP) فالرأس ~1.26 الصدر ~0.91 البطن ~0.61
//    منبطح: الجسم يدور 1.5 راديان حول القدمين (PRONE_ANGLE) ويرتفع 0.17: كل الجسم بين الأرض و~0.6م، والرأس ~1.64م قدّام القدمين
//    hd أقل ارتفاع للرأس | body أقل ارتفاع للصدر/البطن | leg أعلى ارتفاع للرجل | top أعلى نقطة بالجسم | far أبعد نقطة إصابة أفقياً عن القدمين | hf أقل بعد أفقي للرأس
const STN=[{hd:HEAD_Y,body:.5,leg:1.15,top:2.4,far:1.8,hf:0},
  {hd:1.05,body:.38,leg:.85,top:1.9,far:1.9,hf:0},
  {hd:-1,body:-1,leg:.7,top:.95,far:2.6,hf:1.1}];
const cleanSt=v=>v===1||v===2?v:0;
const bodyY=tg=>(tg.y||0)+[1,.65,.3][tg.st|0];   // وسط الجسم تقريباً (لمسافة الانفجارات)
// 3) الجدران + نقاط الظهور: السيرفر يقرأ maps/<اسم الخريطة>.json (يصدّره سكربت export_collision.gd من العميل): boxes=[cx,cy,cz,hx,hy,hz,yaw] وspawns=[[x,z],...]
//    لو الملف مو موجود تتعطل هالفحوصات فقط (ما تنكسر اللعبة)
const MAPD={};const SPAWN_R=8;
function mapData(n){if(typeof n!=='string'||!/^\w{1,12}$/.test(n))return null;if(n in MAPD)return MAPD[n];
  let d=null;try{const j=JSON.parse(fs.readFileSync(path.join(__dirname,'maps',n+'.json'),'utf8')),ok=(a,l)=>Array.isArray(a)&&a.length>=l&&a.every(Number.isFinite);
    d={b:(j.boxes||[]).filter(a=>ok(a,7)),sp:(j.spawns||[]).filter(a=>ok(a,2))}}catch(e){console.warn('no map data for',n,'- wall/spawn checks off')}
  MAPD[n]=d;return d}
// مقطع (a→b) يخترق صندوق مدوّر حول Y؟ (slab test بعد تدوير النقاط لفضاء الصندوق). E تقليص بسيط حتى ما تنحسب الملامسة اختراق
function segBox(a,b,B){const E=.1,c=Math.cos(B[6]),s=Math.sin(B[6]);   // yaw بنفس اتجاه Godot (rotation.y): نحوّل النقطة للفضاء المحلي بمعكوس دورانه
  const L=q=>{const x=q[0]-B[0],z=q[2]-B[2];return[x*c-z*s,q[1]-B[1],x*s+z*c]},o=L(a),e=L(b);let t0=0,t1=1;
  for(let i=0;i<3;i++){const h=B[3+i]-E,d=e[i]-o[i];
    if(Math.abs(d)<1e-9){if(o[i]<-h||o[i]>h)return false}
    else{let u=(-h-o[i])/d,v=(h-o[i])/d;if(u>v){const t=u;u=v;v=t}t0=Math.max(t0,u);t1=Math.min(t1,v);if(t0>t1)return false}}
  return true}
const wallBetween=(md,a,b)=>{if(!md||!md.b.length)return false;for(const B of md.b)if(segBox(a,b,B))return true;return false};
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
const info=R=>R.pl.map(p=>({id:p.id,n:p.n,t:p.t,s:p.s,r:p.rd?1:0,a:p.a|0,g:p.g||'',sk:p.sk||'',pk:p.pkl||p.pk||{b:'',g:'',r:''},lv:p.lv|0}));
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
    DB[p.uk]=o&&typeof o==='object'?o:{n:'',k:0,d:0,r:0,w:0,pt:0,t:Date.now()}}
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
    r=DB[p.uk]={n:'',k:0,d:0,r:0,w:0,pt:0,t:Date.now()}}
  return r}
const stat=p=>{if(!p.uk)return null;const r=DB[p.uk];return r?{k:r.k,d:r.d,r:r.r,w:r.w,pt:r.pt|0}:{k:0,d:0,r:0,w:0,pt:0}};
const sendStats=p=>{const s=stat(p);if(s)send(p,{t:'stats',s})};
function addRound(p,win){const r=rec(p);if(!r)return;r.n=p.n;
  r.k=Math.min(1e9,r.k+(p.k|0));r.d=Math.min(1e9,r.d+(p.d|0));r.pt=Math.min(1e9,(r.pt|0)+(p.pts|0));r.r=Math.min(1e9,r.r+1);if(win)r.w=Math.min(1e9,r.w+1);r.t=Date.now();if(REMOTE)rsave(p.uk);else touchDB()}
// نهاية جولة: لازم لاعبين اثنين أو أكثر. الفوز = أعلى فريق بالقتلات (فريقين) أو أعلى لاعب منفرد (فردي)، والتعادل بدون فائز
function recordRound(R,list){if(list.length<2)return;const win=new Set();
  if(R.gg){if(R.ggw&&list.includes(R.ggw))win.add(R.ggw)}
  else if(R.teams){const s=[0,0];list.forEach(p=>{s[p.t]+=p.k|0});if(s[0]!==s[1]){const wt=s[0]>s[1]?0:1;list.forEach(p=>{if(p.t===wt)win.add(p)})}}
  else{const mx=Math.max(...list.map(p=>p.k|0)),top=list.filter(p=>(p.k|0)===mx);if(mx>0&&top.length===1)win.add(top[0])}
  list.forEach(p=>{addRound(p,win.has(p));sendStats(p)})}
const lobby=R=>bcast(R,{t:'lobby',pl:info(R),teams:R.teams,gg:R.gg|0,host:R.pl[0].id,code:R.code,map:R.map,tm:R.tm,on:R.on});
// vulture النابش الجشع: قتلة = +50 صحة فوراً (مرة كل ثانيتين). نزيد الصحة الأساسية p.hp بدون ما نلمس p.ld فما يتأخر التعافي. الذخيرة عند العميل
function vulture(p,now){if(!(p.pkl&&(p.pkl.g==='vulture'||p.pkl.g==='quickfix'))||!p.al||now-(p.vt||0)<2000)return;p.vt=now;p.hp=Math.min(100,p.hp+50);send(p,{t:'hl',hp:Math.round(hpNow(p,now))})}
const hpNow=(p,t)=>Math.min(100,p.hp+25*(p.pkl&&p.pkl.r==='recover'?1.4:1)*Math.max(0,(t-p.ld-5000)/1000));   // recover تعافٍ سريع: +40%
// ضرر قنبلة: نفس منطق الإصابة (صحة + قتل + إعادة ظهور). الانتحار ما يحسب قتلة
function nade(R,p,tg,dmg,now,ty){   // ty: 'x' متفجرات (frag/mine) | 'f' نار (مولوتوف/حارقة) | بدون = ضرر عادي (اصطدام مباشر). السترة الواقية (vest) تنقص 40% من x و f
  if((ty==='x'||ty==='f')&&tg.pkl&&tg.pkl.r==='vest')dmg*=.6;
  tg.hp=hpNow(tg,now)-dmg;tg.ld=now;
  if(tg.hp<=0){tg.hp=0;tg.al=0;tg.d++;if(tg!==p){p.k++;p.pts=(p.pts|0)+killPts(p);vulture(p,now)}grClear(R,tg);
    send(tg,{t:'hp',hp:0});if(tg!==p)send(p,{t:'hm',head:0,kill:1});
    bm(R,{t:'die',id:tg.id,by:tg===p?'':p.id});
    setTimeout(()=>{if(tg.R===R&&R.on&&tg.im){tg.al=1;tg.hp=100;tg.ld=0;tg.free=1;tg.am={};tg.cr=0;tg.rlw=0;tg.mv=[];tg.st=0;tg.hist=[];grReset(tg)}},3000)}
  else{send(tg,{t:'hp',hp:Math.round(tg.hp)});if(tg!==p)send(p,{t:'hm',head:0,kill:0})}}
function endRound(R){if(!R.on)return;R.on=0;clearTimeout(R.timer);
  if(R.gg&&!R.ggw){const pm=R.pl.filter(p=>p.pm);if(pm.length){const mx=Math.max(...pm.map(p=>p.lv|0)),top=pm.filter(p=>(p.lv|0)===mx);if(top.length===1&&mx>0)R.ggw=top[0]}}   // انتهى الوقت: الفائز أعلى درجة (لو واحد)
  recordRound(R,R.pl.filter(p=>p.pm));
  const m={t:'end',teams:R.teams,gg:R.gg|0,win:R.ggw?R.ggw.id:'',rows:R.pl.filter(p=>p.pm).map(p=>({id:p.id,n:p.n,t:p.t,k:p.k,d:p.d,pt:p.pts|0,a:p.a|0,g:p.g||'',lv:p.lv|0}))};
  R.pl.forEach(p=>{if(p.im)send(p,m);p.im=0;p.pm=0;p.rd=0;p.pkl=null});R.ggw=null;   // الكل يرجع للغرفة وكل واحد لازم يستعد من جديد
  lobby(R)}
// لاعب طلع من الجولة (خروج للغرفة أو انقطع): نبلّغ اللي داخل القيم، وإذا ما بقي إلا واحد تنتهي بعد 3 ثواني
function out(R,p){if(!R.on||!p.im)return;grClear(R,p);p.im=0;p.rd=0;
  const rem=act(R).length,last=rem<2?1:0;
  bm(R,{t:'left',id:p.id,n:p.n,rem,last});
  if(last){const t0=R.t0;setTimeout(()=>{if(R.on&&R.t0===t0&&act(R).length<2)endRound(R)},3000)}}
function leave(p){const R=p.R;if(!R)return;if(R.on&&p.pm){addRound(p,false);p.pm=0}out(R,p);p.R=null;R.pl=R.pl.filter(x=>x!==p);
  if(!R.pl.length){clearTimeout(R.timer);R.on=0;rooms.delete(R.code);return}
  lobby(R)}
// ===== إعادة الاتصال: join مع rj:1 + نفس code وuid يستبدل مكانك القديم (نفس الكائن: صحة/ذخيرة/قتلات/مربع) بدل لاعب جديد
const GRACE=60000;   // مهلة إبقاء اللاعب المنقطع داخل الجولة قبل ما نطلّعه
function resume(np,m){
  const uk=cleanU(m.uid);if(!uk||!m.code)return null;
  const T=rooms.get(String(m.code));if(!T)return null;
  const o=T.pl.find(x=>x.uk===uk&&x!==np);if(!o)return null;
  const ows=o.ws;clearTimeout(o.gone);o.gone=null;
  o.ws=np.ws;o.mc=0;o.live=1;
  if(ows&&ows!==np.ws){try{ows.terminate()}catch(e){}}   // الاتصال القديم الميت (ما يسبب leave لأن p.ws صار غيره)
  const now=Date.now();o.ls=now;o.tk=4;o.vio=0;   // دلو السرعة يتعبّى (بدون free حتى ما يرجّعه فحص نقاط الظهور)
  send(o,{t:'joined',id:o.id,rj:1,on:T.on?1:0,im:o.im?1:0,al:o.al?1:0,hp:Math.round(hpNow(o,now)),k:o.k|0,d:o.d|0});
  lobby(T);
  if(T.on&&o.im)send(o,{t:'resume',map:T.map,tm:T.tm,teams:T.teams,gg:T.gg|0,lv:o.lv|0,w:T.gg?GG[o.lv|0]:undefined,lad:T.gg?GG:undefined,pl:info(T),left:Math.max(0,Math.round((T.t0+T.tm*1000-now)/1000))});
  sendStats(o);return o}
function handle(p,m){
  const now=Date.now(),R=p.R;
  if(m.t==='pg'){send(p,{t:'pg',c:m.c});return}
  if(m.t==='join'){
    if(R)return;p.n=cleanN(m.n)||'لاعب';p.a=cleanA(m.a);p.g=cleanG(m.g);p.sk=cleanS(m.sk);p.pk=cleanPk(m.pk);p.wl=cleanWl(m.wl);p.wlk=null;p.uk=cleanU(m.uid);
    let T;
    if(m.code){T=rooms.get(String(m.code));if(!T)return send(p,{t:'err',m:'الغرفة غير موجودة'});
      if(T.pl.length>=MAXP||T.on)return send(p,{t:'err',m:'الغرفة ممتلئة أو بدأت اللعب',rj:m.rj?1:0})}
    else{let c;do{c=String(1000+Math.floor(Math.random()*9000))}while(rooms.has(c));
      T={code:c,pl:[],teams:1,gg:0,map:'train',on:0,tm:120,timer:null,t0:0};rooms.set(c,T)}
    p.s=pickSlot(T);p.t=p.s<PER?0:1;p.rd=0;p.im=0;p.pm=0;p.R=T;T.pl.push(p);
    send(p,{t:'joined',id:p.id});lobby(T);
    if(REMOTE)loadRec(p).then(()=>{if(p.R)sendStats(p)});else sendStats(p);return}
  if(!R)return;
  // تغيير الصورة أو الاسم (يتحدث عند الكل في الغرفة)
  if(m.t==='rtc'){if(!m.to||!m.d||typeof m.d!=='object')return;const tg=R.pl.find(x=>x.id===m.to);if(tg&&tg!==p)send(tg,{t:'rtc',from:p.id,d:m.d});return}
  if(m.t==='av'){p.a=cleanA(m.a);p.g=cleanG(m.g);if(!R.on)lobby(R);return}
  if(m.t==='wl'){if(R.on)return;p.wl=cleanWl(m.wl);return}   // تجهيز الأسلحة: بس بالغرفة قبل الجولة
  if(m.t==='pk'){if(R.on)return;p.pk=cleanPk(m.pk);lobby(R);return}   // تغيير البيركات: بس بالغرفة قبل الجولة (أثناء الجولة مرفوض)
  if(m.t==='sk'){p.sk=cleanS(m.sk);if(!R.on)lobby(R);return}   // تغيير السكن (يظهر عند الباقين بالجولة الجاية)
  if(m.t==='nm'){const n=cleanN(m.n);if(n){p.n=n;if(!R.on)lobby(R)}return}
  // ينتقل لمربع فاضي (والصف يحدد الفريق)
  if(m.t==='slot'&&!R.on){if(!Number.isInteger(m.s)||m.s<0||m.s>=MAXP||R.pl.some(x=>x.s===m.s))return;p.s=m.s;p.t=m.s<PER?0:1;lobby(R);return}
  // الليدر يطرد لاعب (مو نفسه) إذا هو مو داخل جولة شغالة
  if(m.t==='kick'&&R.pl[0]===p){const tg=R.pl.find(x=>x.id===m.id);if(!tg||tg===p||(R.on&&tg.im))return;send(tg,{t:'kicked'});leave(tg);try{tg.ws.close()}catch(e){}return}
  if(m.t==='mode'&&!R.on&&R.pl[0]===p&&!R.gg){R.teams^=1;lobby(R);return}
  if(m.t==='ready'&&!R.on&&R.pl[0]!==p){p.rd=p.rd?0:1;lobby(R);return}
  if(m.t==='cfg'&&!R.on&&R.pl[0]===p){
    if(/^\w{1,12}$/.test(m.map))R.map=m.map;
    if(+m.tm)R.tm=Math.max(30,Math.min(7200,+m.tm));
    if(m.gg!=null){R.gg=m.gg?1:0;if(R.gg)R.teams=0}   // طور لعبة الأسلحة: فردي دائماً
    lobby(R);return}
  // خروج من القيم الشغال إلى الغرفة (يبقى في الغرفة)
  if(m.t==='quit'){if(R.on&&p.im){out(R,p);lobby(R)}return}
  if(m.t==='go'&&R.pl[0]===p&&!R.on){
    if(m.gg!=null)R.gg=m.gg?1:0;if(R.gg)R.teams=0;
    if(R.pl.length<2)return send(p,{t:'warn',m:'تحتاج لاعبين اثنين على الأقل'});
    if(R.pl.some(x=>x!==p&&!x.rd))return send(p,{t:'warn',m:'لازم كل اللاعبين يضغطون مستعد'});
    if(R.teams&&!(R.pl.some(x=>x.s<PER)&&R.pl.some(x=>x.s>=PER)))return send(p,{t:'warn',m:'لازم يكون لاعب واحد على الأقل بكل فريق'});
    if(/^\w{1,12}$/.test(m.map))R.map=m.map;
    R.tm=Math.max(30,Math.min(7200,+m.tm||R.tm||120));R.on=1;R.t0=now;
    R.pl.forEach(x=>{x.hp=100;x.ld=0;x.al=1;x.k=0;x.d=0;x.pts=0;x.free=1;x.lh=0;x.im=1;x.pm=1;x.rd=0;x.am={};x.cr=0;x.rlw=0;x.mv=[];x.pkl=Object.assign({},x.pk);x.wlk=x.wl?x.wl.slice():null;x.gi=R.gg?{}:grStart(x);x.lv=0;if(R.gg)x.wlk=[GG[0]];x.gl={};x.gn=0;x.glt=0;x.st=0;x.hist=[]});   // بيركات الجولة تتجمّد هنا
    bcast(R,{t:'start',map:R.map,tm:R.tm,teams:R.teams,gg:R.gg|0,lad:R.gg?GG:undefined,pl:info(R)});
    R.timer=setTimeout(()=>endRound(R),R.tm*1000);return}
  if(!R.on||!p.im)return;
  if(m.t==='s'&&p.al){
    let{x,z,yw,pt,st}=m;if(![x,z,yw,pt].every(Number.isFinite))return;
    let y=Number.isFinite(m.y)?Math.max(0,Math.min(30,m.y)):0;
    let fix=0;
    // أول موقع بعد الظهور/بداية الجولة لازم يكون قرب نقطة ظهور حقيقية (لو بيانات الخريطة موجودة) وإلا نرجّعه لأقرب وحدة
    if(p.free){const md=mapData(R.map);if(md&&md.sp.length){let bd=1e9,bx=0,bz=0;for(const q of md.sp){const d=Math.hypot(q[0]-x,q[1]-z);if(d<bd){bd=d;bx=q[0];bz=q[1]}}if(bd>SPAWN_R){x=bx;z=bz;fix=1}}}
    else{const dv=Math.min((now-p.ls)/1000,1),up=(p.y||0)+1.2+10*dv;if(y>up){y=up;p.vio=(p.vio||0)+1}}   // حد لسرعة الصعود (القفز/السلالم أقل بكثير من 10م/ث)
    if(!p.free){
      // دلو سرعة: أقصى سرعة في اللعبة 6.3 م/ث، نسمح بـ7.6 مع تجميع حتى 4 متر (للتأخير). أي زيادة تتقصّ وتتراكم كمخالفة
      const dt=Math.min((now-p.ls)/1000,1);p.tk=Math.min(4,(p.tk==null?4:p.tk)+dt*7.6);
      p.vio=Math.max(0,(p.vio||0)-dt*1.5);
      let d=Math.hypot(x-p.x,z-p.z);
      if(d>p.tk){const k=p.tk/d;p.vio+=d-p.tk;x=p.x+(x-p.x)*k;z=p.z+(z-p.z)*k;d=p.tk}
      p.tk-=d;
      if(p.vio>3&&now-(p.fixT||0)>400){fix=1;p.vio=0;p.fixT=now}
    }else p.tk=4;
    p.free=0;p.x=x;p.z=z;p.y=y;p.ls=now;st=cleanSt(st);p.st=st;
    const hs=p.hist||(p.hist=[]);hs.push({t:now,x,z,st});while(hs.length>2&&now-hs[0].t>1200)hs.shift();
    if(fix)send(p,{t:'fix',x:+x.toFixed(2),z:+z.toFixed(2)});   // يرجّع الغشاش لمكانه الحقيقي
    bm(R,{t:'s',id:p.id,x:+x.toFixed(2),z:+z.toFixed(2),y:+y.toFixed(2),yw,pt,st},p);return}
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
  // رمي قنبلة: السيرفر يتأكد من المخزون ومن أن نقطة الرمي قريبة من مكانك، ثم يبلّغ الباقين ليحاكوا الطيران
  if(m.t==='gr'&&p.al&&!R.gg){
    const G=GR[m.k];if(!G||!p.gi||!(p.gi[m.k]>0))return;
    const gid=m.gid|0;if(gid<=0||(p.gl&&p.gl[gid]))return;
    if(now-(p.glt||0)<400)return;
    const v=[m.x,m.y,m.z,m.vx,m.vy,m.vz];if(!v.every(Number.isFinite))return;
    if(Math.hypot(m.vx,m.vy,m.vz)>G.spd+2.6||Math.hypot(m.x-p.x,m.z-p.z)>4||m.y<-1||m.y>30)return;
    if(m.y<(p.y||0)-.5||m.y>(p.y||0)+2.4)return;      // نقطة الرمي لازم تكون عند يد اللاعب (عين واقف 1.6م + قفزة) مو بارتفاع مزوّر: الارتفاع يطوّل زمن الطيران ويزيد المدى
    p.glt=now;p.gi[m.k]--;p.gl=p.gl||{};
    for(const k of Object.keys(p.gl))if(now-p.gl[k].t>(GR[p.gl[k].k].life||0)+20000)delete p.gl[k];
    const vh=Math.hypot(m.vx,m.vz),tl=(m.vy+Math.sqrt(m.vy*m.vy+19.6*Math.max(0,m.y-.045)))/9.8;
    p.gl[gid]={k:m.k,t:now,x:m.x,y:m.y,z:m.z,vh,tl,Lf:vh*tl,ym:m.y+(m.vy>0?m.vy*m.vy/19.6:0)};
    bm(R,{t:'gr',id:p.id,gid,k:m.k,x:+m.x.toFixed(2),y:+m.y.toFixed(2),z:+m.z.toFixed(2),vx:+m.vx.toFixed(2),vy:+m.vy.toFixed(2),vz:+m.vz.toFixed(2)},p);return}
  // اصطدام قنبلة في الجو بجسم لاعب: ترتد وتدمجه 15 (غير ضرر انفجارها). الرامي يبلّغ، والسيرفر يتحقق: القنبلة له وما انفجرت وما هي mine،
  // والهدف خصم حي، ولكل قنبلة ضربة وحدة على كل هدف، وبعده عن نقطة الرمي ما يتعدى اللي تقطعه القنبلة بالوقت اللي مضى
  if(m.t==='gh'){
    const g=p.gl&&p.gl[m.gid|0];if(!g||g.done)return;const G=GR[g.k];if(!G||g.k==='mine')return;
    const el=now-g.t;if(el<0||el>G.fuse+500)return;
    const tg=R.pl.find(x=>x.id===m.id);if(!tg||tg===p||!tg.im||!tg.al)return;
    if(R.teams&&tg.t===p.t)return;
    g.dh=g.dh||{};if(g.dh[tg.id])return;
    if(Math.hypot(tg.x-g.x,tg.z-g.z)>Math.min(grReach(g,G,el),g.vh*(el/1000+.3)+2.5))return;
    g.dh[tg.id]=1;nade(R,p,tg,DIRECT_HIT,now);return}
  // انفجار قنبلتي: الرامي يرسل مكان الانفجار وقائمة من يطالهم (مع خط رؤية)، والسيرفر يعيد حساب المسافة من أماكنهم عنده
  if(m.t==='gb'){
    const g=p.gl&&p.gl[m.gid|0];if(!g||g.done)return;const G=GR[g.k];
    const el=now-g.t;if(el<(G.arm||G.fuse-500)||el>(G.life||G.fuse)+8000)return;
    const bx=+m.x,by=+m.y,bz=+m.z;if(![bx,by,bz].every(Number.isFinite)||by<-1||by>30)return;
    if(Math.hypot(bx-g.x,bz-g.z)>grReach(g,G,el)||by>g.ym+1.5)return;      // أبعد من اللي تقدر تقطعه بسرعتها/جاذبيتها = غش
    g.done=1;
    bm(R,{t:'gx',id:p.id,gid:m.gid|0,k:g.k,x:+bx.toFixed(2),y:+by.toFixed(2),z:+bz.toFixed(2)},p);
    if(G.fire){g.fire={x:bx,y:by,z:bz,end:now+G.dur,last:0,n:{}};return}   // النار: الضرر يجي لاحقاً من رسائل gf (كل نص ثانية)
    const ids=Array.isArray(m.hits)?m.hits.slice(0,8):[];
    for(const id of ids){
      const tg=R.pl.find(x=>x.id===id);if(!tg||!tg.im||!tg.al)continue;
      if(tg!==p&&R.teams&&tg.t===p.t)continue;
      const d=Math.hypot(tg.x-bx,tg.z-bz,bodyY(tg)-by);if(d>G.r+1.5)continue;
      if(g.k==='frag'){let dmg=0;for(const t of G.tiers)if(d<=t[0]){dmg=t[1];break}if(dmg>0)nade(R,p,tg,dmg,now,'x')}
      else if(g.k==='mine'){if(d<=G.r)nade(R,p,tg,G.dmg,now,'x')}
      else if(g.k==='conc')send(tg,{t:'cc',dur:+(G.dur*Math.max(.25,1-d/G.r)).toFixed(2)})
      else if(g.k==='flash')send(tg,{t:'fl',dur:+(G.dur*Math.max(.25,1-d/G.r)).toFixed(2),x:+bx.toFixed(2),y:+by.toFixed(2),z:+bz.toFixed(2)})}   // smoke: بدون ضرر. flash: العميل يقلّل المدة لو ما كان ناظر لها (يحتاج مكان الانفجار)
    return}
  // نار الحارقة / المولوتوف: الرامي يرسل كل ~0.5ث من يقف فيها، والسيرفر يتحقق من المكان والوقت ويطبّق dps/2 لكل نبضة (حد أقصى للنبضات لكل هدف)
  if(m.t==='gf'){
    const g=p.gl&&p.gl[m.gid|0],F=g&&g.fire;if(!F)return;const G=GR[g.k];
    if(now>F.end+700||now-F.last<400)return;F.last=now;
    const ids=Array.isArray(m.hits)?m.hits.slice(0,8):[];
    for(const id of ids){
      const tg=R.pl.find(x=>x.id===id);if(!tg||!tg.im||!tg.al)continue;
      if(tg!==p&&R.teams&&tg.t===p.t)continue;
      const dx=tg.x-F.x,dz=tg.z-F.z,ty=tg.y||0;
      const inn=G.fire==='floor'?(Math.hypot(dx,dz)<=G.r+1&&Math.abs(ty-F.y)<2.5):(Math.hypot(dx,dz,bodyY(tg)-F.y)<=G.r+1.5);
      if(!inn)continue;
      F.n[id]=(F.n[id]||0)+1;if(F.n[id]>G.dur/500+2)continue;
      nade(R,p,tg,G.dps*.5,now,'f')}
    return}
  // إطلاق صاروخ: السيرفر يتأكد إن عند اللاعب طلقة محسوبة (رسالة fx shot قبلها)، ومعدل الإطلاق، ونقطة الإطلاق عند الفوهة، ثم يبلّغ الباقين ليحاكوا الطيران (صورة فقط)
  if(m.t==='rk'&&p.al){
    const rid=m.rid|0;if(rid<=0||(p.rk&&p.rk[rid]))return;if(!wOK(p,'rpg'))return;
    if(now-(p.rkt||0)<60000/WP.rpg.rpm*.7)return;
    if((p.cr||0)<=0)return;
    const v=[m.x,m.y,m.z,m.dx,m.dy,m.dz];if(!v.every(Number.isFinite))return;
    if(Math.hypot(m.x-p.x,m.z-p.z)>4||m.y<-1||m.y>30)return;
    if(m.y<(p.y||0)-.5||m.y>(p.y||0)+2.4)return;
    const dl=Math.hypot(m.dx,m.dy,m.dz);if(dl<.5||dl>1.5)return;
    p.cr--;p.rkt=now;p.rk=p.rk||{};
    for(const k of Object.keys(p.rk))if(now-p.rk[k].t>RK.life+15000)delete p.rk[k];
    p.rk[rid]={t:now,x:m.x,y:m.y,z:m.z};
    bm(R,{t:'rk',id:p.id,rid,x:+m.x.toFixed(2),y:+m.y.toFixed(2),z:+m.z.toFixed(2),dx:+(m.dx/dl).toFixed(3),dy:+(m.dy/dl).toFixed(3),dz:+(m.dz/dl).toFixed(3)},p);return}
  // انفجار صاروخي: الرامي يرسل مكان الانفجار وقائمة من يطالهم (مع خط رؤية)، والسيرفر يعيد حساب المسافة من أماكنهم عنده ويتحقق إن الصاروخ ما قطع أكثر من سرعته بالوقت اللي مضى
  if(m.t==='rb'){
    const g=p.rk&&p.rk[m.rid|0];if(!g||g.done)return;
    const el=now-g.t;if(el<0||el>RK.life+1500)return;
    const bx=+m.x,by=+m.y,bz=+m.z;if(![bx,by,bz].every(Number.isFinite)||by<-3||by>30)return;
    if(Math.hypot(bx-g.x,bz-g.z)>RK.spd*(el/1000+.3)+3)return;
    g.done=1;
    bm(R,{t:'rx',id:p.id,rid:m.rid|0,x:+bx.toFixed(2),y:+by.toFixed(2),z:+bz.toFixed(2)},p);
    const ids=Array.isArray(m.hits)?m.hits.slice(0,8):[];
    for(const id of ids){
      const tg=R.pl.find(x=>x.id===id);if(!tg||!tg.im||!tg.al)continue;
      if(tg!==p&&R.teams&&tg.t===p.t)continue;
      const d=Math.hypot(tg.x-bx,tg.z-bz,bodyY(tg)-by);if(d>RK.r+1.5)continue;
      let dmg=0;for(const t of RK.tiers)if(d<=t[0]){dmg=t[1];break}
      if(dmg>0)nade(R,p,tg,dmg,now,'x')}
    return}
  if(m.t==='hit'&&p.al){
    const tg=R.pl.find(x=>x.id===m.id);if(!tg||tg===p||!tg.al||!tg.im)return;
    if(R.teams&&tg.t===p.t)return;
    if(!wOK(p,m.w))return;   // سلاح مو بتجهيزك
    const W=WP[m.w]||WP.ar;if(W.rocket)return;if(now-p.lh<60000/W.rpm*.7)return;
    // تعويض التأخير: نرجّع مكان الهدف للوقت اللي كان الرامي يشوفه (بنق + تأخير العرض)
    const lt=Math.max(0,Math.min(500,+m.lt||0)),T=now-lt,hs=tg.hist||[];let gx=tg.x,gz=tg.z;
    if(hs.length){if(T<=hs[0].t){gx=hs[0].x;gz=hs[0].z}else for(let i=hs.length-1;i>=0;i--){if(hs[i].t<=T){const a=hs[i],b=hs[i+1];if(b){const f=(T-a.t)/Math.max(1,b.t-a.t);gx=a.x+(b.x-a.x)*f;gz=a.z+(b.z-a.z)*f}else{gx=a.x;gz=a.z}break}}}
    // نرفض لو اللي ادّعاه العميل عن مكان الهدف بعيد عن مكانه الحقيقي وقتها
    if(Number.isFinite(m.tx)&&Number.isFinite(m.tz)&&Math.hypot(m.tx-gx,m.tz-gz)>3)return;
    const dist=Math.hypot(gx-p.x,gz-p.z);if(dist>150)return;
    if(W.melee&&dist>W.reach+1.5)return;                                             // الطعنة قريبة المدى: الهدف لازم يكون جنبك (مع سماح للتأخير)
    if(![m.hx,m.hy,m.hz,m.sx,m.sz].every(Number.isFinite))return;                 // لازم نقطة الإصابة ومكان الرامي
    if(Math.hypot(m.sx-p.x,m.sz-p.z)>5)return;                                       // مكان الرامي غير منطقي
    if(wallBetween(mapData(R.map),[m.sx,(p.y||0)+1.6,m.sz],[m.hx,m.hy,m.hz]))return;   // الرصاصة تخترق جدار
    const ty=tg.y||0;if(m.hy<ty-.4||m.hy>ty+2.4)return;                              // ارتفاعها ضمن جسمه
    let zn=Number.isInteger(m.part)&&m.part>=1&&m.part<=5?m.part:(m.head?2:1);if(m.head)zn=2;        // منطقة الإصابة
    // الوضعية وقت الطلقة: كل الوضعيات اللي مرّ فيها الهدف من (T-350) لين الحين (الانتقال عند العميل ياخذ ~0.3ث)، وتنقبل الإصابة لو تناسب وحدة منها
    const sts=new Set([tg.st|0]);for(const h of hs)if(h.t>=T-350)sts.add(h.st|0);
    const rel=m.hy-ty,hr=Math.hypot(m.hx-gx,m.hz-gz);let okz=0,okh=0;
    for(const si of sts){const S=STN[si];if(hr>S.far||rel>S.top)continue;                // نقطة الإصابة لازم تكون على جسمه بهالوضعية
      if(zn===2){if(rel>=S.hd&&hr>=S.hf){okh=1;okz=1}else if(rel>=S.body)okz=1}      // رأس بمكان غلط ينحسب صدر (لو مكانه مقبول كصدر)
      else if(zn===5?rel<=S.leg:(zn===1||zn===3)?rel>=S.body:1)okz=1}                 // الرجل ما تكون عند الصدر، والصدر/البطن ما يكونون عند القدم
    if(!okz)return;if(zn===2&&!okh)zn=1;
    if((p.cr||0)<=0)return;p.cr--;                                                   // كل إصابة لازم لها طلقة (ذخيرة/تعبئة محسوبة)
    p.lh=now;const hd=zn===2?1:0,
      dmg=W.dmg*(W.pel?Math.max(1,Math.min(W.pel,m.n|0)):1)*rangeK(W,dist)*zoneK(W,zn);   // الضرر = ضرر السلاح × (عدد الخرطوش اللي أصابت للشوتقن، m.n) × نقص المسافة × منطقة الجسم
    tg.hp=hpNow(tg,now)-dmg;tg.ld=now;
    if(tg.hp<=0){tg.hp=0;tg.al=0;p.k++;p.pts=(p.pts|0)+killPts(p);vulture(p,now);tg.d++;grClear(R,tg);
      send(tg,{t:'hp',hp:0});send(p,{t:'hm',head:hd,kill:1});bm(R,{t:'die',id:tg.id,by:p.id});ggKill(R,p);
      setTimeout(()=>{if(tg.R===R&&R.on&&tg.im){tg.al=1;tg.hp=100;tg.ld=0;tg.free=1;tg.am={};tg.cr=0;tg.rlw=0;tg.mv=[];tg.st=0;tg.hist=[];grReset(tg)}},3000)}
    else{send(tg,{t:'hp',hp:Math.round(tg.hp)});send(p,{t:'hm',head:hd,kill:0})}}
}
wss.on('connection',ws=>{
  let p={id:'p'+nid++,ws,pk:{b:'',g:'',r:''},n:'لاعب',t:0,x:0,z:-300,hp:100,ld:0,al:1,k:0,d:0,lh:0,ls:Date.now(),free:1,R:null,mc:0,live:1,rd:0,im:0,pm:0};
  ws.on('pong',()=>{p.live=1});
  ws.on('message',raw=>{if(++p.mc>200)return;let m;try{m=JSON.parse(raw)}catch(e){return}if(!m||typeof m!=='object')return;
    if(m.t==='join'&&m.rj&&!p.R){const o=resume(p,m);if(o){p=o;return}   // صار هذا الاتصال يمثّل اللاعب القديم
      if(m.code&&!rooms.get(String(m.code)))return send(p,{t:'err',m:'الغرفة غير موجودة',rj:1})}
    handle(p,m)});
  ws.on('close',()=>{
    if(p.ws!==ws)return;   // اتصال قديم انستبدل: ما نسوي شي
    // انقطاع وسط جولة: نعطيه مهلة يرجع (rj) بدل ما نطلّعه فوراً ونحسبها خسارة وننهي الجولة
    if(p.R&&p.R.on&&p.im&&p.uk&&!p.gone){const pp=p;p.gone=setTimeout(()=>{pp.gone=null;if(pp.ws===ws)leave(pp)},GRACE);return}
    leave(p)});
  ws.on('error',()=>{});
});
setInterval(()=>wss.clients.forEach(ws=>{}),1e9).unref();
setInterval(()=>{for(const R of rooms.values())R.pl.forEach(p=>p.mc=0)},1000);
setInterval(()=>wss.clients.forEach(ws=>{if(ws.dead){return ws.terminate()}ws.dead=1;ws.once('pong',()=>{ws.dead=0});try{ws.ping()}catch(e){}}),30000);
srv.listen(process.env.PORT||3000,'0.0.0.0',()=>console.log('up'));
