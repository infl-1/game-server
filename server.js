// سيرفر اللعبة: يحسب الصحة والقتلات والوقت. يخدم index.html (اللعبة) ويستقبل اللاعبين عبر WebSocket
const http=require('http'),fs=require('fs'),path=require('path'),crypto=require('crypto'),{WebSocketServer}=require('ws');
// أسلحة واقعية: كل سلاح له ضرر ومدى ومعدل إطلاق وتعبئة مختلفة (مطابقة لـ weapons.gd)
// dmg ضرر الصدر | r0 أول مسافة يبدأ عندها نقص الضرر | r1 المسافة اللي يوصل عندها لأقل ضرر | mn نسبة الضرر المتبقية عند r1 وما بعدها
// hs مضاعف الرأس | lm مضاعف اليد والرجل | البطن 0.92 لكل الأسلحة
// ===== تصليحات أمنية (v88) =====
// كل بحث بجدول بمفتاح جاي من العميل لازم يمر من has(): بدونها 'constructor' و'__proto__' و'toString' تعدّي وتخرّب الحسابات أو تطيّح السيرفر
const has=(o,k)=>typeof k==='string'&&Object.prototype.hasOwnProperty.call(o,k);
const FXK=['shot','jump','land','reload','shell'];
// أقل إصدار بروتوكول مسموح (net.gd PROTO). 0 = بدون قيد. بعد ما توزع النسخة الجديدة حط MIN_PROTO=1 بمتغيرات البيئة
const MIN_PROTO=+process.env.MIN_PROTO||0;
// ===== إصلاحات v106 (كلها قابلة للتعطيل/الضبط من متغيرات البيئة) =====
const FLY_CHECK=process.env.FLY_CHECK!=='0';                                   // كشف التحليق (يحتاج maps/*.json)
const HS_MIN=+process.env.HS_MIN||20,HS_MAX=+process.env.HS_MAX||.85;          // كشف الرأس الدائم: بعد HS_MIN إصابة بسلاح آلي ونسبة رأس > HS_MAX تتحول الإصابة لصدر
const KILL_GAP=+process.env.KILL_GAP_MS||2000,STATS_MIN_IPS=+process.env.STATS_MIN_IPS||1;   // سقف القتلات المسجلة: قتلة لكل KILL_GAP مللي ثانية | STATS_MIN_IPS=2 يشترط عنوانين مختلفين للتسجيل
const IDLE_MS=+process.env.IDLE_LOBBY_MS||900000,HS_MS=+process.env.HANDSHAKE_MS||30000,MAXCONN_ALL=+process.env.MAXCONN_ALL||2000,LOBBY_MS=+process.env.LOBBY_MS||300;
const RTC_OUT=+process.env.RTC_OUT_BPS||120000,RTC_IN=+process.env.RTC_IN_BPS||160000;   // ميزانية الصوت بالبايت/ثانية: لكل مرسل | لكل مستقبل
const ALLOW_ANY=process.env.ALLOW_ANY_ORIGIN==='1';
// دلو بايتات: يرجع false لو تجاوز المعدل
const bud=(p,k,n,now,rate)=>{const b=p.bk||(p.bk=Object.create(null)),e=b[k]||(b[k]={v:rate*1.5,t:now});e.v=Math.min(rate*1.5,e.v+(now-e.t)/1000*rate);e.t=now;if(e.v<n)return false;e.v-=n;return true};
const MOVE_WALLS=process.env.MOVE_WALLS!=='0';          // رفض الحركة عبر الجدران (عطّله MOVE_WALLS=0 لو حصل رجوع للخلف بالغلط)
const MAXROOMS=+process.env.MAXROOMS||300,MAXCONN_IP=+process.env.MAXCONN_IP||100,MAXJOIN_IP=+process.env.MAXJOIN_IP||60;   // لكل IP: اتصالات متزامنة | انضمامات بالدقيقة (شبكات الجوال والمدارس تشارك IP واحد فلا نشدد)
const ORIGINS=(process.env.ALLOWED_ORIGINS||'').split(',').map(x=>x.trim()).filter(Boolean);   // فاضي = بدون قيد. الاتصال بدون Origin (تطبيق أندرويد) مسموح دائماً
// عنوان اللاعب: ما نصدّق أول قيمة بـ x-forwarded-for لأن العميل يقدر يزوّرها. على Render نقرأ cf-connecting-ip (يحطه Cloudflare)،
// وعلى غيرها آخر قيمة (اللي تضيفها الاستضافة). لو السيرفر مكشوف مباشرة بدون وسيط: DIRECT=1 يتجاهل الهيدرات
const isPriv=a=>{a=String(a||'').replace(/^::ffff:/,'');return a==='::1'||/^(10\.|127\.|192\.168\.|172\.(1[6-9]|2\d|3[01])\.|169\.254\.|100\.(6[4-9]|[7-9]\d|1[01]\d|12[0-7])\.)/.test(a)||/^(fc|fd|fe80)/i.test(a)};
// الهيدرات (cf-connecting-ip / x-forwarded-for) تُصدَّق فقط لو الاتصال جاء من وسيط داخلي (أو TRUST_PROXY=1)؛ غير كذا العميل يزوّرها فيتخطى حدود المعدل
const clientIp=req=>{const h=(req&&req.headers)||{},sock=(req&&req.socket&&req.socket.remoteAddress)||'?';if(process.env.DIRECT==='1')return sock;
  if(process.env.TRUST_PROXY!=='1'&&!isPriv(sock))return sock;
  if(process.env.RENDER&&h['cf-connecting-ip'])return String(h['cf-connecting-ip']).trim();
  return String(h['x-forwarded-for']||'').split(',').pop().trim()||sock};
// تخمين رموز الغرف: ٨ رموز غلط بالدقيقة من نفس العنوان يوقفه، ولو كثر الغلط على السيرفر كله (٢٠٠) يوقف أي عنوان غلط قبلها
const badC=new Map();let badAll=0;
const codeBlocked=ip=>{const n=badC.get(ip)||0;return n>=8||(badAll>=200&&n>=1)};
const codeFail=ip=>{badC.set(ip,(badC.get(ip)||0)+1);badAll++};
setInterval(()=>{badC.clear();badAll=0},60000).unref();
const ipc=new Map(),ipj=new Map(),iph=new Map();
// Origin: بدون Origin (تطبيق أندرويد) مسموح. المتصفح: فقط نفس الموقع أو ما في ALLOWED_ORIGINS (ALLOW_ANY_ORIGIN=1 يفتحها للكل)
const originOK=(o,host)=>{if(!o||ALLOW_ANY)return true;if(ORIGINS.length)return ORIGINS.includes(o);try{return new URL(o).host===host}catch(e){return false}};
const httpOK=ip=>{const n=Date.now();let h=iph.get(ip);if(!h||n-h.t>60000)h={t:n,n:0};iph.set(ip,h);return++h.n<=120};   // 120 طلب HTTP بالدقيقة لكل IP
setInterval(()=>{const n=Date.now();for(const[k,h]of iph)if(n-h.t>60000)iph.delete(k)},60000).unref();
function allowConn(ws,req,ip){
  const o=req&&req.headers&&req.headers.origin;
  if(!originOK(o,req&&req.headers&&req.headers.host)){try{ws.close(1008)}catch(e){}return false}
  if(wss.clients.size>MAXCONN_ALL){try{ws.close(1013)}catch(e){}return false}
  const n=(ipc.get(ip)||0)+1;if(n>MAXCONN_IP){try{ws.close(1013)}catch(e){}return false}
  ipc.set(ip,n);ws.once('close',()=>{const c=(ipc.get(ip)||1)-1;if(c<=0)ipc.delete(ip);else ipc.set(ip,c)});return true}
function joinOK(ip,now){let j=ipj.get(ip);if(!j||now-j.t>60000)j={t:now,n:0};ipj.set(ip,j);return++j.n<=MAXJOIN_IP}
setInterval(()=>{const n=Date.now();for(const[k,j]of ipj)if(n-j.t>60000)ipj.delete(k)},60000).unref();
const thr=(p,k,ms,now)=>{const t=p.th||(p.th=Object.create(null));if(now-(t[k]||0)<ms)return true;t[k]=now;return false};
// أرقام الأسلحة: مصدر واحد هو shipment_godot/data/weapons.json (اللعبة تقرأ نفس الملف). عدّل هناك فقط.
// لو السيرفر مرفوع بدون مجلد اللعبة: انسخ weapons.json جنب server.js
const WPF=[path.join(__dirname,'shipment_godot','data','weapons.json'),path.join(__dirname,'weapons.json')].find(f=>fs.existsSync(f));
if(!WPF)throw new Error('weapons.json not found (shipment_godot/data/weapons.json)');
const WP=JSON.parse(fs.readFileSync(WPF,'utf8'));
// المخزن والتعبئة. السلاح الأبيض عند السيرفر بلا ذخيرة
const WM={};for(const[k,w]of Object.entries(WP))WM[k]=w.melee?{mag:9999,rl:0}:{mag:w.mag,rl:w.rl,st:w.st};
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
  incend:{arm:100,fuse:6000,r:2.6,spd:16,dur:4000,dps:31.625,fire:'sphere'},molotov:{arm:100,fuse:6000,r:3.6,spd:14,dur:6000,dps:23,fire:'floor'},flash:{fuse:1600,r:16,spd:16,dur:5.5}};   // spd = سرعة الرمي في اللعبة (grenades.gd THROW_SPEED / speed) — السيرفر يقبل لين هذي + دفعة الرفع 2.2 + هامش
// أقصى مسافة أفقية تقدر قنبلة تقطعها: طيران حر بلا جدران لين الأرض (أبعد ما يكون) + تدحرج بعد الهبوط + هامش (تأخير الشبكة 0.3ث + الارتدادات/الجاذبية تقصّر دايماً)
function grReach(g,G){
  if(G.life)return g.Lf*1.05+2.5;                               // اللغم يلصق بأول سطح: ما يزيد عن طيرانه الحر
  return g.Lf*1.05+.35*g.vh+2.5}                                // قنبلة: طيرانها الحر + قفزة وتدحرج قصير بعد الهبوط (الاحتكاك يوقفها بسرعة)
// صاروخ الآر بي جي (مطابق لـ rockets.gd): ينطلق 22م/ث ويتسارع لين 58م/ث بعد 0.8ث، عمره الأقصى 7ث. انفجاره: حتى 2.5م ضرر 300، حتى 5م ضرر 140، حتى 7.5م ضرر 60
const RK={spd:58,life:7000,r:7.5,tiers:[[2.5,300],[5,140],[7.5,60]]};
const DIRECT_HIT=15;   // ضرر اصطدام القنبلة بجسم (الانفجار له ضرره الخاص بـ GR)
// نقاط: كل قتلة (بوت ما فيه أونلاين، فقط لاعبين) = 100، والبيرك grit يزيدها 25. تتجمع بالجولة (p.pts) وتنحفظ مع الإحصائيات (pt) عند نهاية الجولة
const KILL_PTS=100,GRIT_PTS=25,killPts=p=>KILL_PTS+(p.pkl&&p.pkl.b==='grit'?GRIT_PTS:0);
const grStart=p=>{const t=p.pkl&&p.pkl.r==='tactician'?2:1;return{frag:1,conc:t,mine:1,smoke:t,incend:1,molotov:1,flash:t}};   // خبير تكتيكي: المعدات التكتيكية (ارتجاجية/دخان/ضوئية) 2 بدل 1
const grReset=(p,keep)=>{p.gi=p.R&&p.R.gg?{}:grStart(p);if(!keep)p.gl={};send(p,{t:'gi'})};
// تبديل العتاد داخل القيم: ٨ث أول الجولة و٦ث بعد كل رسبنة. أي طلقة/طعنة/صاروخ/قنبلة أو مشي أكثر من مترين يقفلها.
// gwin = مدة المهلة اللي ما بدأت (تبدأ مع أول موقع بعد الظهور)، gu = وقت انتهائها، gq = العتاد المنتظر للرسبنة
const GEAR_START=8000,GEAR_RESPAWN=6000,GEAR_LAG=700,GEAR_MOVE=2;
const gearOpen=(p,now)=>p.al&&(p.gwin>0||now<(p.gu||0));
const gearLock=p=>{p.gwin=0;p.gu=0};
function gearApply(R,p,g){p.wl=g.wl;p.wlk=g.wl.slice();p.pk=g.pk;p.pkl=Object.assign({},g.pk);p.sk=g.sk;send(p,{t:'gear',n:g.n,ok:1});bm(R,{t:'gpk',id:p.id,pk:p.pkl,sk:p.sk},p)}
function gearRespawn(R,p){if(p.gq){gearApply(R,p,p.gq);p.gq=null}p.gwin=GEAR_RESPAWN;p.gu=0}
// موت اللاعب أو خروجه: ألغامه تختفي عند الكل (وما تنفجر)
const grClear=(R,p)=>{if(!p.gl)return;let any=0;for(const k of Object.keys(p.gl)){const g=p.gl[k];if(g.k==='mine'&&!g.done){g.done=1;any=1}}if(any)bm(R,{t:'gd',id:p.id},p)};
// ===== طور "لعبة الأسلحة" (gun game): فردي (كل لاعب لنفسه). كل قتلة تنقلك للسلاح التالي بالسلم، وقتلة بالسكين (آخر درجة) = فوز
// السيرفر يحدد سلاح اللاعب (p.wlk) فما يقدر يطلق بسلاح ثاني. القنابل مقفولة. عدّل ترتيب السلم من هنا (آخر واحد لازم يكون knife)
// الترتيب: رشاشات خفيفة > هجومية > ثقيلة (ak, r2, m249) > سنايبرات > شداقن > مسدسات > آر بي جي > سكاكين (كل أسلحة اللعبة 17)
const KL_MAX=200;   // أعلى حد للقتلات يكتبه المضيف (الأقل 1). 0 = بدون حد. طور لعبة الأسلحة يتجاهله دائماً
// حد القتلات: ينتهي الجولة لما لاعب (فردي) أو مجموع فريق (فريقين) يوصل الحد
// سطر اللاعب بالنتائج، ونقاط الفريقين (تشمل قتلات اللي طلع من الغرفة وسط الجولة)
const endRow=p=>({id:p.id,n:p.n,t:p.t,k:p.k,d:p.d,pt:p.pts|0,a:p.a|0,gv:p.gv||'',lv:p.lv|0,out:p.bot||p.im?0:1});
const teamScore=(R,list)=>{const s=[0,0];for(const x of[...list,...(R.quitRows||[])])s[x.t]+=x.k|0;return s};
function klCheck(R){if(!R.on||R.gg||!(R.kl>0))return;
  const pm=R.pl.filter(x=>x.pm);let top=0;
  if(R.teams){const s=teamScore(R,pm);top=Math.max(s[0],s[1])}else for(const x of pm)top=Math.max(top,x.k|0);
  if(top>=R.kl)endRound(R)}
const GG=['smg','mac10','ump','ar','ak74','r1','ak','r2','m249','snp','m200','mosin','benelli','remington','magnum','varyag','rpg','spear','knife'];
function ggKill(R,p){if(!R.gg||!R.on||!p.im)return;
  if((p.lv|0)>=GG.length-1){R.ggw=p;endRound(R);return}   // قتلها بالسكين: فاز
  p.lv=(p.lv|0)+1;p.wlk=[GG[p.lv]];p.am={};p.fs={};p.vb=0;p.rlw=0;p.cr=0;
  send(p,{t:'gw',w:GG[p.lv],lv:p.lv,n:GG.length});bm(R,{t:'gl',id:p.id,lv:p.lv},p)}
const IDX=path.join(__dirname,'index.html');
const srv=http.createServer((q,r)=>{
  if(q.url==='/healthz'){r.end('ok');return}
  if(q.method==='POST'&&q.url==='/fr'){frRoute(q,r);return}   // الأصدقاء لهم حدودهم الخاصة (بالـIP وبالحساب): تحديثهم كل 4ث كان يستهلك حد الـ120 المشترك
  if(!httpOK(clientIp(q))){r.writeHead(429);r.end('slow down');return}
  {const pth=(q.url||'').split('?')[0];if(q.method==='POST'&&/^\/acc\/(register|login|pw|save|logout|check)$/.test(pth)){accRoute(q,r,pth);return}}
  {const pth=(q.url||'').split('?')[0];if(q.method==='POST'&&/^\/acc\/g\/(start|poll)$/.test(pth)){gRoute(q,r,pth);return}if(q.method==='GET'&&pth==='/acc/g/cb'){gCb(q,r);return}}
  if(q.url.split('?')[0]==='/ice'){   // سيرفرات الاتصال الصوتي: STUN + (اختياري) TURN من متغيرات البيئة TURN_URLS / TURN_USER / TURN_PASS
    const l=[{urls:'stun:stun.l.google.com:19302'},{urls:'stun:stun1.l.google.com:19302'}],u=(process.env.TURN_URLS||'').split(',').map(x=>x.trim()).filter(Boolean);
    if(u.length&&process.env.TURN_SECRET){const us=(Math.floor(Date.now()/1000)+3600)+':ks';l.push({urls:u,username:us,credential:crypto.createHmac('sha1',process.env.TURN_SECRET).update(us).digest('base64')})}   // بيانات TURN مؤقتة (ساعة): coturn use-auth-secret
    else if(u.length&&process.env.TURN_USER)l.push({urls:u,username:process.env.TURN_USER,credential:process.env.TURN_PASS||''});
    r.writeHead(200,{'content-type':'application/json','cache-control':'no-store',...(q.headers.origin&&originOK(q.headers.origin,q.headers.host)?{'access-control-allow-origin':q.headers.origin,vary:'origin'}:{})});r.end(JSON.stringify(l));return}
  if(q.url.split('?')[0]==='/top'){   // توب 3 بالقتلات للشاشة الرئيسية
    r.writeHead(200,{'content-type':'application/json','cache-control':'no-store','access-control-allow-origin':'*'});
    r.end(JSON.stringify(TOP.slice(0,3).map(e=>({n:e.n,k:e.k,a:e.a|0,g:e.g||''}))));return}
  {const pth=(q.url||'').split('?')[0];if(q.method==='GET'&&(pth==='/about'||pth==='/privacy'||pth==='/terms')){infoPage(r,pth);return}}   // صفحات تطلبها قوقل لشاشة الموافقة (رئيسية، خصوصية، شروط)
  fs.readFile(IDX,(e,d)=>{if(e){r.writeHead(404);return r.end('index.html missing')}
    r.writeHead(200,{'content-type':'text/html; charset=utf-8','cache-control':'no-cache','x-content-type-options':'nosniff','referrer-policy':'no-referrer'});r.end(d)})});
const wss=new WebSocketServer({server:srv,maxPayload:32768});
const rooms=new Map();let nid=1;
const cleanN=s=>String(s||'').replace(/[\u0000-\u001f\u007f-\u009f\u200b-\u200f\u2028-\u202f\u2060-\u206f\ufeff\[\]<>&"'`\\]/g,'').replace(/\s+/g,' ').trim().slice(0,12);
const SKINS=['Swat','Worker','Farmer','LowPoly','Casual','Jacket','TankTop','Dress'];
const cleanS=k=>SKINS.includes(k)?k:'';   // سكن مسموح فقط (القائمة نفسها بالعميل skin_data.gd)
// المهارات (البيركات): 3 ألوان، بيرك واحد بس لكل لون (b أزرق | g أخضر | r أحمر). السيرفر يقبل بس الأسماء اللي بهذا الجدول (مطابق لـ perk_data.gd)،
// وتتجمّد وقت بداية الجولة (p.pkl): ما أحد يقدر يزيد بيرك ثاني ولا يبدّل بيرك وسط الجولة. الباقي يشوف بيركك من info() فيطبّق تأثيره (الصمت المطبق: صوت الخطوات)
const PERKS={b:['quiet','mask','grit'],g:['tracker','reckless','vulture','ghost','cold','scramble','quickfix','charged'],r:['sneak','recover','vest','brave','slide','tactician','martyr','lungs']};   // الجدد: ghost/cold/scramble/charged/brave/slide/martyr/lungs تأثيرهم عند العميل | quickfix إسعاف سريع (vulture() تحت) | tactician خبير تكتيكي (grStart: قطعة تكتيكية زيادة)   // mask القناع التكتيكي (تأثيره عند اللاعب نفسه) | grit العزيمة: +25 نقطة لكل قتلة (killPts) | r: sneak المتسلل (سرعة +12% عند العميل فقط) | recover تعافٍ سريع (hpNow: تعافي +40%) | vest السترة الواقية (nade: -40% ضرر المتفجرات والنار)
const cleanPk=o=>{const r={b:'',g:'',r:''};if(o&&typeof o==='object')for(const c of['b','g','r'])if(typeof o[c]==='string'&&PERKS[c].includes(o[c]))r[c]=o[c];return r};
// ===== تقوية ضد الغش =====
// 1) تجهيز الأسلحة: العميل يرسل wl (قائمة أسماء) عند الانضمام أو بالغرفة، وتتجمّد عند go مثل البيركات (p.wlk). hit/rk تُرفض لسلاح مو بالتجهيز.
//    STRICT_LOADOUT=1 يرفض أي لاعب ما أرسل تجهيزه (شغّله بعد ما يتحدث العميل لإرسال wl)
const STRICT_LOADOUT=process.env.STRICT_LOADOUT!=='0';   // افتراضياً مفعّل (الغش بحذف wl). عطّله بـ STRICT_LOADOUT=0 لعملاء قدام ما يرسلون wl
const LIGHT=['knife','knife2','knife3','spear','magnum','varyag','rpg'];   // مطابق لـ weapons.gd: سلاح ثقيل واحد + خفيف واحد بس
const cleanWl=a=>{if(!Array.isArray(a))return null;const r=[],got={};for(const w of a.slice(0,6)){if(!has(WP,w))continue;const s=LIGHT.includes(w)?'l':'h';if(!got[s]){got[s]=1;r.push(w)}}return r};
const wOK=(p,w)=>p.wlk&&p.wlk.length?p.wlk.includes(w):!STRICT_LOADOUT;
// 2) الرأس: أقل ارتفاع لنقطة الإصابة فوق قدم الهدف (الواقف طوله ~1.8م). أقل منه تنحسب صدر. عدّله حسب حجم اللاعب بالعميل
const HEAD_Y=1.45;
const HIT_TOL=+process.env.HIT_TOL||2.5,HIT_FAR_K=+process.env.HIT_FAR_K||.85;   // سماح موقع الهدف (م) | مقياس أبعد نقطة إصابة أفقياً (كانا 3 و1.0). لو ظهر رفض لإصابات سليمة ارفعهما بالبيئة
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
const MAPD=Object.create(null);const SPAWN_R=8;
const MAPNAMES=new Set();try{for(const f of fs.readdirSync(path.join(__dirname,'maps')))if(/^\w{1,12}\.json$/.test(f))MAPNAMES.add(f.slice(0,-5))}catch(e){}
if(!MAPNAMES.size){console.warn('!! مجلد maps/ ناقص: فحوصات الجدران ونقاط الظهور والتحليق معطلة');if(process.env.REQUIRE_MAPS==='1'){console.error('REQUIRE_MAPS=1 والخرائط ناقصة');process.exit(1)}MAPNAMES.add('train');MAPNAMES.add('ship')}
const validMap=n=>typeof n==='string'&&MAPNAMES.has(n);   // فقط الخرائط الموجودة فعلاً: ما ينفع تعطّل فحص الجدران بخريطة وهمية
function mapData(n){if(!validMap(n))return null;if(has(MAPD,n))return MAPD[n];
  let d=null;try{const j=JSON.parse(fs.readFileSync(path.join(__dirname,'maps',n+'.json'),'utf8')),ok=(a,l)=>Array.isArray(a)&&a.length>=l&&a.every(Number.isFinite);
    d={ffa:(j.ffa||[]).filter(a=>ok(a,3)),b:(j.boxes||[]).filter(a=>ok(a,7)),sp:(j.spawns||[]).filter(a=>ok(a,2))};let ex=0;for(const B of d.b)ex=Math.max(ex,Math.abs(B[0])+Math.max(B[3],B[5]),Math.abs(B[2])+Math.max(B[3],B[5]));for(const q of d.sp)ex=Math.max(ex,Math.abs(q[0]),Math.abs(q[1]));d.ext=Math.max(300,ex+150)}catch(e){console.warn('no map data for',n,'- wall/spawn checks off')}
  if(d)d.n=n;MAPD[n]=d;return d}
// مقطع (a→b) يخترق صندوق مدوّر حول Y؟ (slab test بعد تدوير النقاط لفضاء الصندوق). E تقليص بسيط حتى ما تنحسب الملامسة اختراق
function segBox(a,b,B){const E=.1,c=Math.cos(B[6]),s=Math.sin(B[6]);   // yaw بنفس اتجاه Godot (rotation.y): نحوّل النقطة للفضاء المحلي بمعكوس دورانه
  const L=q=>{const x=q[0]-B[0],z=q[2]-B[2];return[x*c-z*s,q[1]-B[1],x*s+z*c]},o=L(a),e=L(b);let t0=0,t1=1;
  for(let i=0;i<3;i++){const h=B[3+i]-E,d=e[i]-o[i];
    if(Math.abs(d)<1e-9){if(o[i]<-h||o[i]>h)return false}
    else{let u=(-h-o[i])/d,v=(h-o[i])/d;if(u>v){const t=u;u=v;v=t}t0=Math.max(t0,u);t1=Math.min(t1,v);if(t0>t1)return false}}
  return true}
// فلتر سريع قبل الفحص الدقيق: الصندوق البعيد عن الخط ما ينفحص (نفس النتيجة وأخف على المعالج)
const wallBetween=(md,a,b)=>{if(!md||!md.b.length)return false;
  const x0=Math.min(a[0],b[0]),x1=Math.max(a[0],b[0]),y0=Math.min(a[1],b[1]),y1=Math.max(a[1],b[1]),z0=Math.min(a[2],b[2]),z1=Math.max(a[2],b[2]);
  for(const B of md.b){const r=B.r||(B.r=Math.hypot(B[3],B[5]));
    if(B[0]+r<x0||B[0]-r>x1||B[2]+r<z0||B[2]-r>z1||B[1]+B[4]<y0||B[1]-B[4]>y1)continue;
    if(segBox(a,b,B))return true}
  return false};
// ارتفاع أعلى سطح تحت النقطة (أعلى صندوق يحتويها أفقياً وسطحه ≤ y+0.6): للكشف عن التحليق
function groundY(md,x,z,y){let g=0;for(const B of md.b){const c=Math.cos(B[6]),sn=Math.sin(B[6]),dx=x-B[0],dz=z-B[2],lx=dx*c-dz*sn,lz=dx*sn+dz*c;
  if(Math.abs(lx)<=B[3]&&Math.abs(lz)<=B[5]){const t=B[1]+B[4];if(t<=y+.6&&t>g)g=t}}return g}
const cleanA=a=>Number.isInteger(a)&&a>=0&&a<12?a:0;
// أبعاد الـJPEG من ترويسته (علامة SOF): ملف صغير جداً يقدر يدّعي 65535×65535 فيحجز المفكّك عند كل اللاعبين غيغابايتات (قنبلة صورة). الصور الشرعية 48×48
function jpegDimsOK(b,max){max=max||256;const n=b.length;let i=2;
  while(i+3<n){if(b[i]!==0xFF)return false;const mk=b[i+1];
    if(mk===0xFF){i++;continue}
    if(mk>=0xC0&&mk<=0xCF&&mk!==0xC4&&mk!==0xC8&&mk!==0xCC){if(i+8>=n)return false;const h=b.readUInt16BE(i+5),w=b.readUInt16BE(i+7);return w>=1&&h>=1&&w<=max&&h<=max}
    if(mk===0xD8||(mk>=0xD0&&mk<=0xD7)||mk===0x01||mk===0x00){i+=2;continue}
    const l=b.readUInt16BE(i+2);if(l<2)return false;i+=2+l}
  return false}
const GMAX=20000;   // أقصى طول لرابط الصورة (data URL): مطابق لـ avatars.gd (MAX_LEN 19000). الصورة تُرسل مرة واحدة لكل مشاهد (رسالة pic) وقوائم الغرفة تحمل gv فقط
const cleanG=g=>{if(typeof g!=='string'||g.length>GMAX||!/^data:image\/jpeg;base64,[A-Za-z0-9+\/]+={0,2}$/.test(g))return'';
  try{const b=Buffer.from(g.slice(23),'base64');if(b.length<100||b[0]!==0xFF||b[1]!==0xD8||b[2]!==0xFF||b[b.length-2]!==0xFF||b[b.length-1]!==0xD9)return'';if(!jpegDimsOK(b))return''}catch(e){return''}return g};   // لازم JPEG حقيقي (بداية FFD8FF ونهاية FFD9)
const MAXP=8,PER=MAXP/2,SPMAX=15;   // 4 فوق + 4 تحت: الصف الأول فريق 0 والثاني فريق 1
function pickSlot(R){const used=new Set(R.pl.map(x=>x.s)),row=r=>{for(let i=r*PER;i<(r+1)*PER;i++)if(!used.has(i))return i;return -1};
  if(R.teams){const c0=R.pl.filter(x=>x.s<PER).length,f=c0<=R.pl.length-c0?0:1,s=row(f);return s>=0?s:row(1-f)}
  const s=row(0);return s>=0?s:row(1)}
// p.rd = مستعد في الغرفة | p.im = داخل الجولة الشغالة | p.pm = شارك في الجولة (للنتائج)
// تجميع المواقع: عملاء v>=1 تتجمع لهم رسائل s وترسل دفعة وحدة (sb) كل 33ms. أي رسالة ثانية تفرّغ الدفعة قبلها فيبقى الترتيب
const flushS=p=>{const q=p.sq;if(!q||!q.length)return;p.sq=[];if(p.ws.readyState===1)p.ws.send('{"t":"sb","s":['+q.join(',')+']}')};
const send=(p,m)=>{flushS(p);if(p.ws.readyState===1)p.ws.send(JSON.stringify(m))};
const sendRaw=(p,t)=>{flushS(p);if(p.ws.readyState===1)p.ws.send(t)};
const sendS=(R,m,ex)=>{const t=JSON.stringify(m),f=x=>{if(x===ex||x.ws.readyState!==1)return;if((x.v|0)>=1)(x.sq||(x.sq=[])).push(t);else sendRaw(x,t)};R.pl.forEach(x=>x.im&&f(x));(R.sp||[]).forEach(f)};
const bcast=(R,m,ex)=>{const t=JSON.stringify(m);R.pl.forEach(p=>p!==ex&&sendRaw(p,t));(R.sp||[]).forEach(p=>sendRaw(p,t))};          // كل اللي في الغرفة
const bm=(R,m,ex)=>{const t=JSON.stringify(m);R.pl.forEach(p=>p.im&&p!==ex&&sendRaw(p,t));(R.sp||[]).forEach(p=>sendRaw(p,t))};        // بس اللي داخل القيم
const act=R=>R.pl.filter(x=>x.im);
const gvOf=g=>g?crypto.createHash('sha1').update(g).digest('hex').slice(0,10):'';
const setG=(p,g)=>{p.g=g;p.gv=gvOf(g)};
// الصورة تُرسل لكل مشاهد مرة واحدة (رسالة pic) ولين تتغير: x.seen[id]=gv. القوائم (lobby/start/resume/end) تحمل gv فقط. الترتيب على نفس الاتصال مضمون: pic تسبق القائمة
function sendPics(R,x){const sn=x.seen||(x.seen={});for(const q of R.pl)if(q!==x&&q.g&&sn[q.id]!==q.gv){sn[q.id]=q.gv;send(x,{t:'pic',id:q.id,gv:q.gv,g:q.g})}}
const picsAll=R=>{R.pl.forEach(x=>sendPics(R,x));(R.sp||[]).forEach(x=>sendPics(R,x))};
const LD=R=>{const l=R.ld;return l&&(R.pl.includes(l)||(R.sp||[]).includes(l))?l:R.pl.find(x=>!x.bot)||(R.sp||[])[0]||R.pl[0]};   // الليدر: R.ld (ممكن يكون مشاهد) وإلا أول لاعب
const LDMSG=new Set(['kick','vmute','lead','botteam','mode','cfg','go','bot','botgun','botlv']);   // رسائل الليدر: تمر حتى لو هو مشاهد
const info=R=>R.pl.map(p=>({id:p.id,n:p.n,t:p.t,s:p.s,r:p.rd||p.bot?1:0,vm:p.vm?1:0,a:p.a|0,gv:p.gv||'',sk:p.sk||'',wl:p.wl||[],st:stat(p),pk:p.pkl||p.pk||{b:'',g:'',r:''},lv:p.lv|0,bg:p.bg||''}));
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
    {const ks=Object.keys(DB);if(ks.length>=MAXDB){let q=ks[0];for(const k of ks)if((DB[k].t||0)<(DB[q].t||0))q=k;if(!retry.has(q))delete DB[q]}}
    DB[p.uk]=o&&typeof o==='object'?o:{n:'',k:0,d:0,r:0,w:0,pt:0,t:Date.now()}}
  catch(e){console.error('redis load',e.message)}}
let DB={};if(!REMOTE)try{DB=JSON.parse(fs.readFileSync(DB_FILE,'utf8'))}catch(e){if(e.code!=='ENOENT'){console.error('players.json تالف: نسخة احتياطية',e.message);try{fs.copyFileSync(DB_FILE,DB_FILE+'.bad-'+Date.now())}catch(_){}}}
if(!DB||typeof DB!=='object'||Array.isArray(DB))DB={};
let dirty=0,saveT=null;
function flush(){if(!dirty)return;dirty=0;
  try{fs.mkdirSync(DATA_DIR,{recursive:true});const tmp=DB_FILE+'.tmp';fs.writeFileSync(tmp,JSON.stringify(DB));fs.renameSync(tmp,DB_FILE)}   // كتابة ملف مؤقت ثم استبدال: ما يتخرب الملف لو انقطع التيار
  catch(e){console.error('save failed',e.message);dirty=1}}
function touchDB(){dirty=1;if(!saveT)saveT=setTimeout(()=>{saveT=null;flush()},3000)}
let uxs=[];process.on('uncaughtException',e=>{console.error('uncaught',e&&e.stack||e);const n=Date.now();uxs=uxs.filter(t=>n-t<60000);uxs.push(n);if(uxs.length>=10){try{flush();aflush()}catch(_){}process.exit(1)}});   // 10 أخطاء بالدقيقة: نحفظ ونخرج ليعيد المنصّة التشغيل
process.on('unhandledRejection',e=>console.error('unhandled',e&&e.stack||e));
for(const sg of['SIGTERM','SIGINT'])process.on(sg,()=>{flush();process.exit(0)});
const cleanU=u=>typeof u==='string'&&/^[a-f0-9]{32}$/.test(u)?crypto.createHash('sha256').update(u).digest('hex').slice(0,32):'';
// ===== حسابات: بريد + كلمة سر، وجهاز واحد فقط في نفس الوقت =====
// - الحساب مربوط بهوية اللاعب (uid) فإحصائياته وترتيبه ينتقلون معه لأي جهاز. المخزّن: scrypt لكلمة السر (ما نحفظها نفسها) + البريد
//   (Redis: a:<sha256(email)> و au:<sha256(uid)>، وبدون Redis ملف accounts.json)
// - أي uid مربوط بحساب لا يدخل غرفة بدون توكن الجلسة الحالية. تسجيل الدخول من جهاز جديد يلغي توكن القديم ويطرده من الغرفة
// - ما فيه تحقق من ملكية البريد ولا "نسيت كلمة السر" (يحتاج خدمة إرسال بريد)
const LINK_BODY=70000,ACCF=path.join(DATA_DIR,'accounts.json');
const linkIP=new Map();
const linkLim=(ip,kind,max,win)=>{const n=Date.now(),k=kind+ip;let e=linkIP.get(k);if(!e||n-e.t>win)e={t:n,n:0};linkIP.set(k,e);return++e.n<=max};
// تخمين كلمة السر: العدّاد يزيد عند كل محاولة (ما يتجاوزه تخمين متوازي) ويرجع خطوة لو نجحت (الدخول الصحيح ما يحسب).
// شبكة/جهاز دخل بنجاح قبل (آخر 30 يوم) ما يتأثر بالحد العام على البريد: مهاجم يسوي ٤٠ محاولة فاشلة من عناوين متفرقة ما يقفل صاحب الحساب المعتاد
const linkBack=(ip,kind)=>{const e=linkIP.get(kind+ip);if(e&&e.n>0)e.n--};
const okIP=new Map();
setInterval(()=>{const n=Date.now();for(const[k,e]of linkIP)if(n-e.t>3600000)linkIP.delete(k)},60000).unref();
function readBody(q,cb){let n=0,dead=0;const ch=[];q.on('data',c=>{if(dead)return;n+=c.length;if(n>LINK_BODY){dead=1;cb(null);q.destroy();return}ch.push(c)});q.on('end',()=>{if(!dead)cb(Buffer.concat(ch).toString('utf8'))});q.on('error',()=>{})}
let FA={a:{},u:{}};if(!REMOTE)try{FA=JSON.parse(fs.readFileSync(ACCF,'utf8'))}catch(e){if(e.code!=='ENOENT')console.error('accounts.json تالف',e.message)}
if(!FA||typeof FA.a!=='object'||typeof FA.u!=='object')FA={a:{},u:{}};
let adirty=0,asaveT=null;
function aflush(){if(!adirty)return;adirty=0;try{fs.mkdirSync(DATA_DIR,{recursive:true});const tmp=ACCF+'.tmp';fs.writeFileSync(tmp,JSON.stringify(FA));fs.renameSync(tmp,ACCF)}catch(e){console.error('accounts save failed',e.message);adirty=1}}
const touchA=()=>{adirty=1;if(!asaveT)asaveT=setTimeout(()=>{asaveT=null;aflush()},1500)};
for(const sg of['SIGTERM','SIGINT'])process.on(sg,aflush);
const rnd=n=>crypto.randomBytes(n).toString('hex');
const ACH=new Map(),UKM=new Map();
const tokH=t=>crypto.createHash('sha256').update(String(t)).digest('hex');
const newTok=a=>{const t=rnd(24);a.th=tokH(t);delete a.tok;return t};
const tokOK=(a,t)=>{t=String(t||'');return a.th?safeEq(a.th,tokH(t)):safeEq(a.tok,t)};   // a.tok القديم (نص عادي) يبقى مقبولاً لين أول دخول ثم يتحول لـ hash
// ACC_KEY (اختياري): يشفّر uid المخزّن بالحساب (AES-256-GCM) فتسريب الملف/Redis ما يكشف معرّفات الأجهزة
const AKEY=process.env.ACC_KEY?crypto.createHash('sha256').update(process.env.ACC_KEY).digest():null;
const encU=u=>{if(!AKEY)return u;const iv=crypto.randomBytes(12),c=crypto.createCipheriv('aes-256-gcm',AKEY,iv),ct=Buffer.concat([c.update(u,'utf8'),c.final()]);return 'enc:'+iv.toString('hex')+ct.toString('hex')+c.getAuthTag().toString('hex')};
const decU=s=>{if(typeof s!=='string'||!s.startsWith('enc:'))return s||'';if(!AKEY)return '';try{const b=Buffer.from(s.slice(4),'hex'),d=crypto.createDecipheriv('aes-256-gcm',AKEY,b.subarray(0,12));d.setAuthTag(b.subarray(b.length-16));return Buffer.concat([d.update(b.subarray(12,b.length-16)),d.final()]).toString('utf8')}catch(e){return ''}};
const ehOf=e=>crypto.createHash('sha256').update(e).digest('hex');
const safeEq=(a,b)=>typeof a==='string'&&typeof b==='string'&&a.length>0&&a.length===b.length&&crypto.timingSafeEqual(Buffer.from(a),Buffer.from(b));
async function accGet(eh){let r=ACH.get(eh);if(r)return r;
  if(REMOTE){const v=await rcmd(['GET','a:'+eh]);if(v){try{r=JSON.parse(v)}catch(e){r=null}}}else r=FA.a[eh]||null;
  if(r){if(ACH.size>3000)ACH.clear();ACH.set(eh,r)}return r}
async function accPut(r,nx){
  if(REMOTE){const x=await rcmd(nx?['SET','a:'+r.eh,JSON.stringify(r),'NX']:['SET','a:'+r.eh,JSON.stringify(r)]);if(nx&&x!=='OK')return false}
  else{if(nx&&FA.a[r.eh])return false;FA.a[r.eh]=r;touchA()}
  ACH.set(r.eh,r);return true}
async function ukOwner(uk){const c=UKM.get(uk);if(c&&Date.now()-c.t<300000)return c.eh;
  const eh=REMOTE?(await rcmd(['GET','au:'+uk])||''):(FA.u[uk]||'');
  if(UKM.size>20000)UKM.clear();UKM.set(uk,{eh,t:Date.now()});return eh}
async function ukBind(uk,eh){
  if(REMOTE){const x=await rcmd(['SET','au:'+uk,eh,'NX']);if(x!=='OK')return false}
  else{if(FA.u[uk])return false;FA.u[uk]=eh;touchA()}
  UKM.set(uk,{eh,t:Date.now()});return true}
async function ukUnbind(uk){if(REMOTE)await rcmd(['DEL','au:'+uk]);else{delete FA.u[uk];touchA()}UKM.delete(uk)}
// بوابة الدخول للغرف: uid مربوط بحساب يحتاج التوكن الحالي
async function gate(uk,tok){if(!uk)return'ok';const eh=await ukOwner(uk);if(!eh)return'ok';const a=await accGet(eh);return a&&tokOK(a,tok)?'ok':'login'}
function kickUk(uk,why){for(const R of[...rooms.values()])for(const p of[...R.pl,...(R.sp||[])])if(p.uk===uk){send(p,{t:'kicked',r:why||'login'});if(p.gone){clearTimeout(p.gone);p.gone=null}try{p.ws.close()}catch(e){}leave(p)}}
// scrypt: 3 عمليات بنفس الوقت كحد أقصى (يستهلك ذاكرة ومعالج)
let scN=0;const scW=[];
function scr(pw,salt){return new Promise((res,rej)=>{const run=()=>{scN++;crypto.scrypt(pw,Buffer.from(salt,'hex'),32,{N:16384,r:8,p:1,maxmem:64<<20},(e,k)=>{scN--;const w=scW.shift();if(w)w();e?rej(e):res(k.toString('hex'))})};
  if(scN<3)run();else if(scW.length>30)rej(new Error('busy'));else scW.push(run)})}
const DUMMY_SALT='00'.repeat(16);
const cleanE=e=>{if(typeof e!=='string')return'';e=e.trim().toLowerCase();return e.length<=120&&/^[^\s@]{1,64}@[^\s@]{1,190}\.[^\s@]{2,24}$/.test(e)?e:''};
const cleanP=p=>typeof p==='string'&&p.length>=8&&p.length<=64?p:'';
const maskE=e=>{const i=e.indexOf('@');return e.slice(0,Math.min(2,i))+'***'+e.slice(i)};
const RTC_K={vh:'number',vx:'number',v:'string',q:'number',r:'number'};   // الصوت: مفاتيح معروفة فقط (مطابق لـ voice.gd)، السيرفر ما يمرر JSON عشوائي
const BADK=new Set(['__proto__','constructor','prototype']);
const snapClean=(v,d)=>{if(v===null||typeof v==='boolean')return v;if(typeof v==='number')return Number.isFinite(v)?v:0;if(typeof v==='string')return v.length<=20000?v:'';
  if(d>=5)return null;
  if(Array.isArray(v))return v.slice(0,64).map(x=>snapClean(x,d+1));
  if(typeof v==='object'){const o={};let n=0;for(const k of Object.keys(v)){if(n>=64)break;if(BADK.has(k)||!/^\w{1,32}$/.test(k))continue;o[k]=snapClean(v[k],d+1);n++}return o}
  return null};
const okSnap=s=>s&&typeof s==='object'&&!Array.isArray(s)&&JSON.stringify(s).length<=50000?snapClean(s,0):null;   // حدود العمق/المفاتيح/الأنواع (لقطة الحساب تنحمّل عند عميل غيرك)
const cleanUid=u=>typeof u==='string'&&/^[a-f0-9]{32}$/.test(u)?u:'';
// ===== الأصدقاء (v269): طلب واحد POST /fr. الشات بالذاكرة فقط (ينمسح مع إعادة تشغيل السيرفر)
const CHAT=new Map(),UNR=new Map(),SEEN=new Map();
const fidGet=async f=>REMOTE?await rcmd(['GET','f:'+f]):(FA.f||{})[f];
async function fidSet(f,eh){if(REMOTE)return(await rcmd(['SET','f:'+f,eh,'NX']))==='OK';FA.f=FA.f||{};if(FA.f[f])return false;FA.f[f]=eh;touchA();return true}
const BUSY=new Map(),MSG_TTL=12*3600*1000,EVS=new Map(),ASK=new Map();
const fresh=c=>(c||[]).filter(x=>Date.now()-x.at<MSG_TTL);
setInterval(()=>{for(const[k,c]of CHAT){const f=fresh(c);if(f.length)CHAT.set(k,f);else CHAT.delete(k)}
  for(const[k,l]of EVS)if(l.every(x=>Date.now()-x.at>90000))EVS.delete(k);
  for(const[k,t]of ASK)if(Date.now()-t>120000)ASK.delete(k)},60000).unref();
const pushEv=(to,ev)=>{const l=(EVS.get(to)||[]).filter(x=>x.id!==ev.id&&Date.now()-x.at<90000);l.push({...ev,at:Date.now()});EVS.set(to,l.slice(-10))};
function frStat(uk){
  for(const R of rooms.values()){const me=[...R.pl,...(R.sp||[])].find(p=>p.uk===uk&&!p.gone);if(!me)continue;
    const mode=(R.gg?'لعبة الأسلحة':R.teams?'فرق':'فردي')+' - '+(R.map==='ship'?'السفينة':'القطار');
    return R.on&&(me.im||me.spec)?{st:'match',mode,min:R.t0?Math.max(0,Math.floor((Date.now()-R.t0)/60000)):0}:{st:'room',mode}}
  return null}
const presence=(h,uk)=>frStat(uk)||(Date.now()-(BUSY.get(h)||0)<45000?{st:'match',mode:'تدريب'}:null);
// بطاقة الملف الشخصي: إحصائيات حساب واحد. null = ما قدرنا نحمّلها (ما نعرض أصفار غلط)
const statsOf=async uk=>{if(!uk)return null;await loadRec({uk});return REMOTE&&!DB[uk]?null:stat({uk})};
function frRoute(q,r){
  const out=(c,o)=>{r.writeHead(c,{'content-type':'application/json','cache-control':'no-store'});r.end(JSON.stringify(o))};
  if(!linkLim(clientIp(q),'Fi',3000,60000))return out(429,{e:'slow'});
  readBody(q,async txt=>{try{
    let m;try{m=JSON.parse(txt)}catch(e){}
    const uid=m&&cleanUid(m.uid);if(!uid)return out(400,{e:'bad'});
    const uk=cleanU(uid),eh=await ukOwner(uk),a=eh&&await accGet(eh);
    if(!a||!tokOK(a,m.tok))return out(401,{e:'login'});
    if(!linkLim(uk,'F',90,60000))return out(429,{e:'slow'});
    a.fr=a.fr||[];a.rq=a.rq||[];
    while(!a.fid){const f=String(crypto.randomInt(1e7,1e8));if(await fidSet(f,a.eh)){a.fid=f;await accPut(a)}}
    SEEN.set(a.eh,Date.now());if(m.busy===true)BUSY.set(a.eh,Date.now());else BUSY.delete(a.eh);
    if(m.a!==undefined){const av=cleanA(m.a),g=m.g===undefined?a.ag||'':cleanG(m.g);if(av!==a.av||g!==(a.ag||'')){a.av=av;a.ag=g;await accPut(a)}}
    const have=Array.isArray(m.have)?m.have:[];const nm=cleanN(m.n);if(nm&&nm!==a.nm){a.nm=nm;await accPut(a)}
    const id=typeof m.id==='string'?m.id:'',oh=/^\d{8}$/.test(id)?await fidGet(id):'',o=oh&&oh!==a.eh?await accGet(oh):null;
    const key=o&&[a.eh,o.eh].sort().join();let note='';
    if(m.op&&m.op!=='poll'){
      if(!['add','ok','del','msg','req'].includes(m.op))return out(400,{e:'bad'});
      if(m.op==='add'&&!linkLim(uk,'Ad',10,600000))return out(200,{note:'طلبات إضافة كثيرة، انتظر شوي'});
      if(!o)return out(200,{note:'ما لقيت لاعب بهذا الرقم'});
      const ping=m.op==='req'||(m.op==='msg'&&!!m.room&&!m.go);   // دعوة أو طلب انضمام: مرة كل 30ث لنفس الشخص
      const busy=presence(o.eh,o.uk)?.st==='match';
      if(m.op==='msg'&&!linkLim(uk,'M',20,60000))return out(200,{note:'رسائل كثيرة، انتظر دقيقة'});
      if(ping&&busy)return out(200,{note:'خويك داخل قيم'});
      if(ping&&!linkLim(a.eh+o.eh,'I',1,30000))return out(200,{note:'انتظر 30 ثانية قبل تعيدها'});
      o.fr=o.fr||[];o.rq=o.rq||[];const friend=a.fr.includes(o.eh);
      const link=()=>{a.rq=a.rq.filter(x=>x!==o.eh);o.rq=o.rq.filter(x=>x!==a.eh);if(a.fr.length<100&&o.fr.length<100){a.fr.push(o.eh);o.fr.push(a.eh);note='صرتوا أصدقاء'}else note='القائمة ممتلئة'};
      if(m.op==='add'){if(friend)note='هو صديقك من قبل';else if(a.rq.includes(o.eh))link();else{if(!o.rq.includes(a.eh)&&o.rq.length<50)o.rq.push(a.eh);note='انرسل طلب الإضافة'}}
      else if(m.op==='ok'&&a.rq.includes(o.eh)){if(m.yes)link();else a.rq=a.rq.filter(x=>x!==o.eh)}
      else if(m.op==='del'){a.fr=a.fr.filter(x=>x!==o.eh);o.fr=o.fr.filter(x=>x!==a.eh);CHAT.delete(key)}
      else if(m.op==='msg'&&friend){const t=(typeof m.text==='string'?m.text:'').replace(/[\u0000-\u001f\u202a-\u202e\u2066-\u2069]/g,' ').trim().slice(0,200),room=typeof m.room==='string'&&/^\d{5}$/.test(m.room)?m.room:'';
        if(t||room){const c=fresh(CHAT.get(key));c.push({f:a.fid,t,room,at:Date.now()});CHAT.set(key,c.slice(-40));if(CHAT.size>5000)CHAT.delete(CHAT.keys().next().value);
          const u=UNR.get(o.eh)||{};u[a.fid]=(u[a.fid]|0)+1;UNR.set(o.eh,u);
          if(room){const asked=ASK.delete(o.eh+a.eh);pushEv(o.eh,{id:a.fid,n:a.nm||'لاعب',type:m.go&&asked?'go':'inv',room})}}}
      else if(m.op==='req'&&friend&&presence(o.eh,o.uk)?.st==='room'){ASK.set(a.eh+o.eh,Date.now());pushEv(o.eh,{id:a.fid,n:a.nm||'لاعب',type:'req'});note='انرسل طلب الانضمام'}
      await accPut(a);await accPut(o);
    }
    const u=UNR.get(a.eh)||{};let chat=[];
    if(o&&a.fr.includes(o.eh)){chat=fresh(CHAT.get(key));delete u[o.fid]}
    const info=l=>async h=>{const x=await accGet(h);if(!x)return null;const gh=x.ag?ehOf(x.ag).slice(0,12):'',on=Date.now()-(SEEN.get(h)||0)<45000;
      return{av:x.av|0,gh,g:gh&&!have.includes(gh)?x.ag:undefined,...(l===a.fr&&presence(h,x.uk)),ago:SEEN.has(h)?Math.floor((Date.now()-SEEN.get(h))/60000):-1,id:x.fid,n:x.nm||'لاعب',on,u:u[x.fid]|0}};
    const list=async l=>(await Promise.all(l.map(info(l)))).filter(Boolean);
    const fr=(await list(a.fr)).sort((x,y)=>y.on-x.on);
    const ev=(EVS.get(a.eh)||[]).filter(x=>Date.now()-x.at<90000&&fr.some(p=>p.id===x.id));EVS.delete(a.eh);
    let card;   // pf: 'me' أو رقم صديق / صاحب طلب (مو أي رقم)
    if(typeof m.pf==='string'){let t=m.pf==='me'?a:null;
      if(!t&&/^\d{8}$/.test(m.pf)){const h=await fidGet(m.pf);if(h&&(a.fr.includes(h)||a.rq.includes(h)))t=await accGet(h)}
      const s=t&&await statsOf(t.uk);if(s)card={q:m.pf,s}}
    out(200,{card,ev,me:a.fid,note,fr,rq:await list(a.rq),chat});
  }catch(e){console.error('fr',e&&e.message);out(500,{e:'srv'})}});
}
function accRoute(q,r,path){
  const ip=clientIp(q),H={'content-type':'application/json','cache-control':'no-store'},out=(c,o)=>{r.writeHead(c,H);r.end(JSON.stringify(o))};
  readBody(q,async txt=>{
    try{
      if(txt===null)return out(413,{e:'big'});
      let m;try{m=JSON.parse(txt)}catch(e){m=null}
      if(!m||typeof m!=='object')return out(400,{e:'bad'});
      if(path==='/acc/register'){
        if(!linkLim(ip,'R',5,3600000))return out(429,{e:'slow'});
        const em=cleanE(m.email),pw=cleanP(m.pw),uid=cleanUid(m.uid),sn=okSnap(m.snap)||{};
        if(!em||!pw||!uid)return out(400,{e:'bad'});
        const eh=ehOf(em),uk=cleanU(uid);
        if(await accGet(eh))return out(409,{e:'exists'});
        if(await ukOwner(uk))return out(409,{e:'uid_bound'});
        const salt=rnd(16),h=await scr(pw,salt),tok=rnd(24),rec={eh,em,salt,h,uid:encU(uid),uk,snap:sn,th:tokH(tok),at:Date.now()};
        if(!(await ukBind(uk,eh)))return out(409,{e:'uid_bound'});
        if(!(await accPut(rec,true))){await ukUnbind(uk);return out(409,{e:'exists'})}
        return out(200,{tok,em:maskE(em)});
      }
      if(path==='/acc/login'||path==='/acc/pw'){
        if(!linkLim(ip,'L',20,600000))return out(429,{e:'slow'});
        const em=cleanE(m.email),pw=typeof m.pw==='string'&&m.pw.length<=64?m.pw:'',npw=path==='/acc/pw'?cleanP(m.npw):'';
        if(!em||!pw||(path==='/acc/pw'&&!npw))return out(400,{e:'bad'});
        const eh=ehOf(em);
        const kn=okIP.get(ip+eh),known=!!kn&&Date.now()-kn<2592e6;
        if(!linkLim(ip+eh,'E',6,600000)||(!known&&!linkLim(eh,'G',40,600000)))return out(429,{e:'slow'});   // تخمين كلمة السر الفاشل: 6 لكل شبكة و40 إجمالاً بكل 10 دقائق (الناجح لا يحسب)
        const a=await accGet(eh);
        if(!a){await scr(pw,DUMMY_SALT);return out(401,{e:'cred'})}
        if(!safeEq(await scr(pw,a.salt),a.h))return out(401,{e:'cred'});
        linkBack(ip+eh,'E');if(!known)linkBack(eh,'G');if(okIP.size>20000)okIP.clear();okIP.set(ip+eh,Date.now());   // نجح: يرجّع المحاولة من العدّاد ويحفظ الشبكة كمعروفة
        if(path==='/acc/pw'){a.salt=rnd(16);a.h=await scr(npw,a.salt)}
        const nt=newTok(a);await accPut(a);kickUk(a.uk,'login');                    // يلغي توكن الجهاز القديم ويطرده من غرفته
        return out(200,path==='/acc/pw'?{tok:nt}:{uid:decU(a.uid),tok:nt,snap:a.snap||{},em:maskE(a.em)});
      }
      // الباقي يحتاج جلسة صالحة
      const uid=cleanUid(m.uid),uk=cleanU(uid);
      if(!uid||!linkLim(ip,'A',60,600000))return out(uid?429:400,{e:uid?'slow':'bad'});
      const eh=await ukOwner(uk),a=eh&&await accGet(eh);
      if(!a||!tokOK(a,m.tok))return out(401,{e:'login'});
      if(path==='/acc/check')return out(200,{ok:1,em:maskE(a.em)});
      if(path==='/acc/logout'){a.th='';delete a.tok;await accPut(a);return out(200,{ok:1})}
      if(path==='/acc/save'){
        const sn=okSnap(m.snap);if(!sn)return out(400,{e:'bad'});
        if(!linkLim(uk,'S',6,60000))return out(429,{e:'slow'});
        a.snap=sn;await accPut(a);return out(200,{ok:1});
      }
      out(404,{e:'nf'});
    }catch(e){console.error('acc',path,e&&e.message||e);out(500,{e:'busy'})}
  });
}
// ===== الدخول بحساب قوقل: المتصفح يسجّل عند قوقل، واللعبة تأخذ النتيجة برمز تأكيد من 6 أرقام (يمنع ربط حسابك بجهاز غيرك).
// يحتاج متغيرات البيئة: GOOGLE_CLIENT_ID و GOOGLE_CLIENT_SECRET (عميل OAuth من نوع Web) ، والعنوان العام PUBLIC_URL (أو RENDER_EXTERNAL_URL تلقائي على Render).
// رابط الرجوع المسجل عند قوقل: <PUBLIC_URL>/acc/g/cb
const G_ID=process.env.GOOGLE_CLIENT_ID||'',G_SEC=process.env.GOOGLE_CLIENT_SECRET||'',G_ON=!!(G_ID&&G_SEC);
const G_BASE=(process.env.PUBLIC_URL||process.env.RENDER_EXTERNAL_URL||'').replace(/\/$/,'');
const G_TOKEN_URL=process.env.GOOGLE_TOKEN_URL||'https://oauth2.googleapis.com/token',G_AUTH_URL=process.env.GOOGLE_AUTH_URL||'https://accounts.google.com/o/oauth2/v2/auth';
const GP=new Map(),G_TTL=600000;   // sid -> {sec, t, st:'wait'|'ok', em, cc, n}
setInterval(()=>{const n=Date.now();for(const[k,v]of GP)if(n-v.t>G_TTL)GP.delete(k)},60000).unref();
const gPage=(r,code,title,body)=>{r.writeHead(code,{'content-type':'text/html; charset=utf-8','cache-control':'no-store','referrer-policy':'no-referrer','x-content-type-options':'nosniff'});
  r.end('<!doctype html><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><title>'+title+'</title><body style="font-family:sans-serif;background:#111;color:#eee;text-align:center;padding:48px 16px" dir="rtl"><h2>'+title+'</h2>'+body+'</body>')};
async function gCb(q,r){
  try{
    const ip=clientIp(q);if(!linkLim(ip,'GC',30,600000))return gPage(r,429,'محاولات كثيرة','<p>انتظر قليلاً.</p>');
    const u=new URL(q.url,'http://x'),sid=u.searchParams.get('state')||'',code=u.searchParams.get('code')||'',p=/^[a-f0-9]{32}$/.test(sid)?GP.get(sid):null;
    if(!G_ON||!p||p.st!=='wait'||Date.now()-p.t>G_TTL)return gPage(r,400,'انتهت المحاولة','<p>ارجع للعبة وابدأ من جديد.</p>');
    if(u.searchParams.get('error')||!code||code.length>2048){GP.delete(sid);return gPage(r,400,'ما تم تسجيل الدخول','<p>ارجع للعبة وحاول مرة ثانية.</p>')}
    const tr=await fetch(G_TOKEN_URL,{method:'POST',headers:{'content-type':'application/x-www-form-urlencoded'},signal:AbortSignal.timeout(8000),
      body:new URLSearchParams({code,client_id:G_ID,client_secret:G_SEC,redirect_uri:G_BASE+'/acc/g/cb',grant_type:'authorization_code'}).toString()});
    const tj=await tr.json().catch(()=>null);
    // الرمز وصل من قوقل مباشرة عبر TLS، فلا حاجة للتحقق من توقيع id_token؛ نتحقق من الجمهور والجهة والبريد والصلاحية
    let pl=null;try{pl=JSON.parse(Buffer.from(String(tj&&tj.id_token).split('.')[1],'base64url').toString('utf8'))}catch(e){}
    const em=pl?cleanE(pl.email):'';
    if(!tr.ok||!pl||pl.aud!==G_ID||!['https://accounts.google.com','accounts.google.com'].includes(pl.iss)||!(pl.email_verified===true||pl.email_verified==='true')||!(pl.exp*1000>Date.now())||!em){
      GP.delete(sid);return gPage(r,400,'ما تم تسجيل الدخول','<p>قوقل رفض الطلب. ارجع للعبة وحاول مرة ثانية.</p>')}
    p.st='ok';p.em=em;p.cc=String(crypto.randomInt(100000,1000000));p.t=Date.now();
    gPage(r,200,'تم ✅','<p>ارجع للعبة وأدخل هذا الرمز:</p><p style="font-size:48px;letter-spacing:10px;direction:ltr;margin:24px 0">'+p.cc+'</p><p style="color:#999">لا تعطي هذا الرمز لأحد.</p>');
  }catch(e){console.error('gcb',e&&e.message||e);gPage(r,500,'السيرفر مشغول','<p>ارجع للعبة وحاول بعد قليل.</p>')}
}
function gRoute(q,r,path){
  const ip=clientIp(q),H={'content-type':'application/json','cache-control':'no-store'},out=(c,o)=>{r.writeHead(c,H);r.end(JSON.stringify(o))};
  readBody(q,async txt=>{
    try{
      if(txt===null)return out(413,{e:'big'});
      let m;try{m=JSON.parse(txt)}catch(e){m=null}
      if(!m||typeof m!=='object')return out(400,{e:'bad'});
      if(!G_ON||!G_BASE)return out(503,{e:'off'});
      if(path==='/acc/g/start'){
        if(!linkLim(ip,'GS',10,600000))return out(429,{e:'slow'});
        if(GP.size>=3000)return out(429,{e:'slow'});
        const sid=rnd(16),sec=rnd(24);GP.set(sid,{sec,t:Date.now(),st:'wait',n:0});
        const url=G_AUTH_URL+'?'+new URLSearchParams({client_id:G_ID,redirect_uri:G_BASE+'/acc/g/cb',response_type:'code',scope:'openid email',state:sid,prompt:'select_account'}).toString();
        return out(200,{sid,sec,url});
      }
      // /acc/g/poll : يؤكد الرمز ثم يدخل الحساب (إن وُجد) أو ينشئه بتقدم هذا الجهاز
      if(!linkLim(ip,'GP',30,600000))return out(429,{e:'slow'});
      const sid=typeof m.sid==='string'&&/^[a-f0-9]{32}$/.test(m.sid)?m.sid:'',p=sid?GP.get(sid):null;
      if(!p||!safeEq(p.sec,String(m.sec||''))||Date.now()-p.t>G_TTL)return out(410,{e:'gone'});
      if(p.st!=='ok')return out(409,{e:'wait'});
      if(++p.n>5){GP.delete(sid);return out(410,{e:'gone'})}
      if(!safeEq(p.cc,String(m.cc||'').trim()))return out(401,{e:'cc'});
      const em=p.em,eh=ehOf(em);let a=await accGet(eh);
      if(a){
        GP.delete(sid);if(!a.g){a.g=1;a.h=''}   // قوقل أثبت ملكية البريد: نلغي كلمة سر سجّلها غير المالك قبل التحقق
        const nt=newTok(a);await accPut(a);kickUk(a.uk,'login');
        return out(200,{mode:'login',uid:decU(a.uid),tok:nt,snap:a.snap||{},em:maskE(a.em),np:a.h?0:1});
      }
      const uid=cleanUid(m.uid),sn=okSnap(m.snap)||{};
      if(!uid)return out(400,{e:'bad'});
      const uk=cleanU(uid);
      if(await ukOwner(uk))return out(409,{e:'uid_bound'});
      const nt=rnd(24),rec={eh,em,salt:rnd(16),h:'',uid:encU(uid),uk,snap:sn,th:tokH(nt),at:Date.now(),g:1};   // h فاضي: ما في كلمة سر (الدخول بقوقل فقط)
      if(!(await ukBind(uk,eh)))return out(409,{e:'uid_bound'});
      if(!(await accPut(rec,true))){await ukUnbind(uk);return out(409,{e:'exists'})}
      GP.delete(sid);
      return out(200,{mode:'register',tok:nt,em:maskE(em),np:1});
    }catch(e){console.error('gacc',path,e&&e.message||e);out(500,{e:'busy'})}
  });
}
// ===== صفحات تعريفية بسيطة لشاشة موافقة قوقل: /about  /privacy  /terms   (البريد اختياري: متغير CONTACT_EMAIL)
function infoPage(r,pth){
  const mail=(process.env.CONTACT_EMAIL||'').replace(/[^\w.@+-]/g,''),ct=mail?'<p>للتواصل / Contact: '+mail+'</p>':'';
  const T={
    '/about':['Shipment','<p>لعبة Shipment: لعبة تصويب أونلاين للجوال. / Shipment is an online mobile shooter game.</p><p>يمكنك تسجيل الدخول بحساب قوقل أو بالبريد وكلمة السر لحفظ تقدمك ومتابعته من أي جهاز. / You can sign in with Google or with email and password to keep your progress.</p><p><a href="/privacy">سياسة الخصوصية / Privacy</a> · <a href="/terms">الشروط / Terms</a></p>'+ct],
    '/privacy':['سياسة الخصوصية / Privacy Policy','<p>عند الدخول بحساب قوقل نطلب بريدك الإلكتروني فقط (النطاقان openid وemail). لا نصل إلى بريدك ولا ملفاتك ولا جهات اتصالك. / When you sign in with Google we only receive your email address (openid, email scopes). We never access your mail, files or contacts.</p><p>نخزّن البريد وتقدمك في اللعبة (الاسم والصورة والعتاد والإعدادات والإحصائيات) لنعيدها لك على أي جهاز. لا نبيع بياناتك ولا نشاركها مع أحد. / We store your email and game progress (name, avatar, loadout, settings, stats) to restore it on any device. We do not sell or share your data.</p><p>لحذف حسابك وبياناتك راسلنا. / To delete your account and data, contact us.</p>'+ct],
    '/terms':['الشروط / Terms of Service','<p>باستخدامك اللعبة توافق على اللعب بنزاهة وعدم الغش أو إساءة استخدام الخدمة. قد نوقف الحسابات المخالفة. اللعبة تُقدَّم كما هي دون ضمان. / By using the game you agree to play fairly and not to cheat or abuse the service. We may suspend violating accounts. The game is provided as is, without warranty.</p>'+ct]};
  const [t,b]=T[pth];r.writeHead(200,{'content-type':'text/html; charset=utf-8','cache-control':'public, max-age=3600','x-content-type-options':'nosniff'});
  r.end('<!doctype html><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><title>'+t+'</title><body style="font-family:sans-serif;background:#111;color:#eee;max-width:640px;margin:0 auto;padding:32px 16px;line-height:1.7"><h2>'+t+'</h2>'+b+'</body>')}
function rec(p){if(!p.uk)return null;let r=DB[p.uk];
  if(!r){if(REMOTE)return null;   // مع Redis ما ننشئ سجل جديد هنا (ينشأ بعد التحميل) حتى لا نكتب فوق القديم
    const ks=Object.keys(DB);
    if(ks.length>=MAXDB){let o=ks[0];for(const k of ks)if(DB[k].t<DB[o].t)o=k;if(Date.now()-DB[o].t<2592e6)return null;delete DB[o]}   // ما نطرد سجل نشط (آخر 30 يوم): كان الإغراق بـ uids جديدة يمسح إحصائيات الناس   // ممتلئ: نحذف الأقدم نشاطاً
    r=DB[p.uk]={n:'',k:0,d:0,r:0,w:0,pt:0,t:Date.now()}}
  return r}
const stat=p=>{if(!p.uk)return null;const r=DB[p.uk];return r?{k:r.k,d:r.d,r:r.r,w:r.w,pt:r.pt|0}:{k:0,d:0,r:0,w:0,pt:0}};
const sendStats=p=>{const s=stat(p);if(s)send(p,{t:'stats',s})};
function addRound(p,win,cap){const r=rec(p);if(!r)return;r.n=p.n;
  r.k=Math.min(1e9,r.k+Math.min(p.k|0,cap||1e9));r.d=Math.min(1e9,r.d+(p.d|0));r.pt=Math.min(1e9,(r.pt|0)+Math.min(p.pts|0,(cap||1e9)*(KILL_PTS+GRIT_PTS)));r.r=Math.min(1e9,r.r+1);if(win)r.w=Math.min(1e9,r.w+1);r.t=Date.now();if(REMOTE)rsave(p.uk);else touchDB();topPut(p.uk,r,p)}
// ===== توب 3 (الشاشة الرئيسية): أعلى الحسابات بمجموع القتلات. نحفظ بس أعلى 10 (الاسم + الصورة) بملف top.json أو مفتاح top في Redis،
// وتنقرأ من GET /top (أول 3). الصورة تنحفظ بس لهالعشرة، مو لكل اللاعبين.
const TOPN=10,TOP_FILE=path.join(DATA_DIR,'top.json');let TOP=[];
const topClean=a=>Array.isArray(a)?a.filter(e=>e&&typeof e.u==='string'&&Number.isFinite(e.k)):[];
function topMerge(list){for(const e of topClean(list)){const i=TOP.findIndex(x=>x.u===e.u);if(i<0)TOP.push(e);else if(e.k>TOP[i].k)TOP[i]=e}
  TOP.sort((a,b)=>b.k-a.k);if(TOP.length>TOPN)TOP.length=TOPN}
function topSave(){const j=JSON.stringify(TOP);if(REMOTE){rcmd(['SET','top',j]).catch(e=>console.error('redis top',e.message));return}
  try{fs.mkdirSync(DATA_DIR,{recursive:true});fs.writeFileSync(TOP_FILE+'.tmp',j);fs.renameSync(TOP_FILE+'.tmp',TOP_FILE)}catch(e){console.error('top save',e.message)}}
function topPut(uk,r,p){if(!uk||!(r.k>0))return;const e={u:uk,n:r.n||p.n||'لاعب',k:r.k,a:p.a|0,g:p.g||''};const i=TOP.findIndex(x=>x.u===uk);
  if(i>=0)TOP[i]=e;else if(TOP.length<TOPN||r.k>TOP[TOP.length-1].k)TOP.push(e);else return;
  TOP.sort((a,b)=>b.k-a.k);if(TOP.length>TOPN)TOP.length=TOPN;topSave()}
if(REMOTE)rcmd(['GET','top']).then(v=>{try{topMerge(JSON.parse(v||'[]'))}catch(e){}}).catch(e=>console.error('redis top load',e.message));
else{try{topMerge(JSON.parse(fs.readFileSync(TOP_FILE,'utf8')))}catch(e){}
  topMerge(Object.keys(DB).filter(k=>(DB[k].k|0)>0).map(k=>({u:k,n:DB[k].n||'لاعب',k:DB[k].k|0,a:0,g:''})))}   // أول تشغيل: من السجلات القديمة (بدون صورة)

// نهاية جولة: لازم لاعبين اثنين أو أكثر. الفوز = أعلى فريق بالقتلات (فريقين) أو أعلى لاعب منفرد (فردي)، والتعادل بدون فائز
const capK=(R,now)=>R.tl0?Math.max(1,Math.ceil((now-R.tl0)/KILL_GAP)):1;   // أقصى قتلات منطقية خلال الجولة (يمنع تضخيم المتصدرين)
const timeUp=R=>R.tg>0&&Date.now()-R.tg>=R.tm*1000-1000;   // خلص وقت الجولة
// list فيها البوتات عشان حساب الفائز، لكن التسجيل للبشر فقط
function recordRound(R,list){const hm=list.filter(p=>!p.bot);if(list.length<2||!hm.length)return;if(new Set(hm.map(p=>p.ip)).size<STATS_MIN_IPS)return;const cap=capK(R,Date.now()),win=new Set();
  if(R.gg){if(R.ggw&&list.includes(R.ggw))win.add(R.ggw)}
  else if(R.teams){const s=teamScore(R,list);if(((R.kl>0&&Math.max(s[0],s[1])>=R.kl)||timeUp(R))&&s[0]!==s[1]){const wt=s[0]>s[1]?0:1;list.forEach(p=>{if(p.t===wt&&p.im)win.add(p)})}}
  else{const inn=list.filter(p=>p.im),mx=Math.max(0,...inn.map(p=>p.k|0)),top=inn.filter(p=>(p.k|0)===mx);const done=(R.kl>0&&mx>=R.kl)||timeUp(R);   // فوز فقط إذا المباراة كملت (وصلت القتلات أو خلص الوقت)، مو بالطلوع منها
    if(done&&mx>0&&top.length===1)win.add(top[0])}
  hm.forEach(p=>{addRound(p,win.has(p),cap);sendStats(p)})}
const lobbyNow=R=>{R.lq=0;R.lt=Date.now();if(!R.pl.length)return;picsAll(R);bcast(R,{t:'lobby',pl:info(R),teams:R.teams,gg:R.gg|0,op:R.op|0,kl:R.gg?0:(R.kl|0),host:LD(R).id,sp:(R.sp||[]).map(x=>({id:x.id,n:x.n,i:x.si,vm:x.vm?1:0})),code:R.code,map:R.map,tm:R.tm,on:R.on})};
// تجميع رسائل الغرفة: أقصى رسالة كل LOBBY_MS (كل رسالة تحمل صور كل اللاعبين: كانت تضخّم عرض النطاق)
const spHp=(R,p,hp)=>{if(!R||!R.sp||!R.sp.length)return;const m=JSON.stringify({t:'ph',id:p.id,hp:Math.max(0,Math.min(100,Math.round(hp))),rg:p.pkl&&p.pkl.r==='recover'?1.4:1});R.sp.forEach(x=>sendRaw(x,m))};   // صحة لاعب للمشاهدين (التعافي يحسبه المشاهد بنفس معادلة hpNow)
const specAm=(R,id,w,a,r)=>{if(!R.sp||!R.sp.length)return;const m=JSON.stringify({t:'am',id,w,a,r});R.sp.forEach(x=>sendRaw(x,m))};
const specSync=(T,o)=>{if(!T.on)return;lobbyNow(T);const now=Date.now();   // مشاهد دخل/رجع وسط الجولة: يشوف الجولة مباشرة (ما ينتظر ولا ينحسب)
  send(o,{t:'resume',map:T.map,tm:T.tm,teams:T.teams,gg:T.gg|0,op:T.op|0,lad:T.gg?GG:undefined,pl:info(T).map((q,i)=>({...q,k:T.pl[i].k|0,d:T.pl[i].d|0,w:T.pl[i].cw||'',hp:T.pl[i].al?Math.round(hpNow(T.pl[i],now)):0})),kl:T.gg?0:(T.kl|0),qs:teamScore(T,[]),left:T.tg?Math.max(0,Math.round((T.tg+T.tm*1000-now)/1000)):T.tm,...(T.ph===1?{pre:1}:{})})};
const lobby=R=>{const w=LOBBY_MS-(Date.now()-(R.lt||0));if(w<=0){clearTimeout(R.lqt);lobbyNow(R)}else if(!R.lq){R.lq=1;R.lqt=setTimeout(()=>lobbyNow(R),w)}};
// vulture النابش الجشع: قتلة = +50 صحة فوراً (مرة كل ثانيتين). نزيد الصحة الأساسية p.hp بدون ما نلمس p.ld فما يتأخر التعافي. الذخيرة عند العميل
// الذخيرة الإجمالية: لكل سلاح، عدد الطلقات الممكنة بالحياة الواحدة = مخزن + احتياطي البداية (نفس حساب العميل: 4 مخازن ×1.15، والشداقن/آر بي جي أرقام ثابتة) + مكافأة النابش الجشع. تتصفّر مع كل ظهور/جولة. بدون عدّ التعبئات لأن الشداقن تتعبأ خرطوشة خرطوشة. وضع لعبة الأسلحة: بلا حد
const RSV=w=>WP[w].res??Math.round(WM[w].mag*4*1.15);
const shotCap=(p,w)=>{const m=WM[w].mag,r=RSV(w),v=p.vb|0;return m+r+v*(m+Math.ceil(r*.2)+1)};
function vulture(p,now){if(p.pkl&&p.pkl.g==='vulture')p.vb=(p.vb|0)+1;if(!(p.pkl&&(p.pkl.g==='vulture'||p.pkl.g==='quickfix'))||!p.al||now-(p.vt||0)<2000)return;p.vt=now;p.hp=Math.min(100,p.hp+50);send(p,{t:'hl',hp:Math.round(hpNow(p,now))});spHp(p.R,p,hpNow(p,now))}
const hpNow=(p,t)=>Math.min(100,p.hp+25*(p.pkl&&p.pkl.r==='recover'?1.4:1)*Math.max(0,(t-p.ld-5000)/1000));   // recover تعافٍ سريع: +40%
// ضرر قنبلة: نفس منطق الإصابة (صحة + قتل + إعادة ظهور). الانتحار ما يحسب قتلة
// الرسبنة: 4 ثواني مع إعادة القتل، وإذا تخطاها اللاعب ترجع عند 2.5 ثانية (مو قبل)
// مجموع ضرر كل مهاجم وعدد إصاباته (للوحة إعادة القتل)
// صاروخ الكروز (كيلستريك): السيرفر يحسب نقاط "بدون موت" بنفسه. الانتحار وارد، الزملاء ما يتضررون
const CM={cost:700,r:14};
// طائرة الاستطلاع: الأرقام مطابقة لـ scripts/uav.gd (الكشف نفسه عند العميل)
const UV={cost:400,life:45000,hp:450,pulse:4000};
// النبضة: أماكن الأعداء (بدون غوست) تروح لصاحب الطائرة وتيمه فقط
function uavPulse(R,u){const p=u.o,d=R.pl.filter(o=>o!==p&&o.im&&o.al&&!o.pr&&!o.gone&&!(R.teams&&o.t===p.t)&&!(o.pkl&&o.pkl.g==='ghost')).map(o=>[+o.x.toFixed(1),+o.z.toFixed(1)]);
  const s=JSON.stringify({t:'uav',id:p.id,k:'p',d});R.pl.forEach(q=>{if(q.im&&(q===p||(R.teams&&q.t===p.t)))sendRaw(q,s)})}
function uavEnd(R,u,k){const i=(R.uavs||[]).indexOf(u);if(i<0)return;R.uavs.splice(i,1);clearTimeout(u.tm);bm(R,{t:'uav',id:u.o.id,k})}
function uavCall(R,p){if(!p.al||!p.uv||R.gg||R.ph!==3)return;const L=R.uavs||(R.uavs=[]);if(L.some(u=>u.o===p))return;
  p.uv=0;const u={o:p,hp:UV.hp,born:Date.now()};L.push(u);u.tm=setTimeout(()=>uavEnd(R,u,'e'),UV.life);bm(R,{t:'uav',id:p.id,k:'in'})}
function uavHit(R,p,now,m){const u=((m.h?R.helis:R.uavs)||[]).find(u=>u.o.id===m.id);
  if(!u||!R.on||R.ph!==3||u.o===p||(R.teams&&u.o.t===p.t))return;
  // الصحة: استطلاع 450، هليكوبتر 1000. الكروز 700، RPG 500، ولازم يكون فيه صاروخ منطلق فعلاً (ضربة وحدة لكل صاروخ)
  const hurt=n=>{u.hp-=n;if(u.hp>0)return;if(!m.h)return uavEnd(R,u,'boom');
    const i=R.helis.indexOf(u);if(i>=0){R.helis.splice(i,1);bm(R,{t:'heli',id:u.o.id,k:'boom'})}};
  if(m.w==='cruise'){const el=now-(p.cmt||0);if(p.cmt&&p.uvc!==p.cmt&&el>1500&&el<30000){p.uvc=p.cmt;hurt(700)}return}
  if(m.w==='rpg'){if(p.rkt&&p.uvr!==p.rkt&&now-p.rkt<8000){p.uvr=p.rkt;hurt(500)}return}
  if(!p.al||!wOK(p,m.w)||!has(WP,m.w))return;const W=WP[m.w];
  if(W.rocket||W.melee||now-(p.uvh||0)<60000/W.rpm*.7)return;
  p.uvh=now;hurt(W.dmg*(W.pel?4:1))}
function skKill(p){p.sk=(p.sk|0)+killPts(p);if(p.sk>=UV.cost&&!p.ug){p.ug=1;p.uv=1}if(p.sk>=CM.cost&&!p.skg){p.skg=1;p.cm=1}if(p.sk>=HL.cost&&!p.hlg){p.hlg=1;p.hl=1}}
// ===== هليكوبتر (كيلستريك 1300): تحوم فوق الماب، وكل شي (الكشف واللف والإطلاق والضرر) هنا. الأرقام مطابقة لـ scripts/heli.gd
const HL={hp:1000,cost:1300,life:50000,arrive:2500,y:15,turn:1.3,sweep:.6,range:28,fov:1,ghost:.6,lock:1200,gap:1500,dmg:49,hit:.95,hitMv:.7,mv:1.5,aim:.12,keep:400,safe:1500};
const HOVER={ship:[0,0,6,6],train:[0,34.5,7,18]};
const angW=a=>Math.atan2(Math.sin(a),Math.cos(a));
const HMAP={ship:[20,-20,20],train:[30,-15,75]};
function heliCall(R,p,now,m){
  if(!p.al||!p.hl||R.gg||R.ph!==3)return;const H=R.helis||(R.helis=[]);if(H.some(h=>h.o===p))return;
  p.hl=0;const b=HMAP[R.map]||HMAP.ship,c=HOVER[R.map]||HOVER.ship,cl=(v,lo,hi,d)=>Number.isFinite(v)?Math.max(lo,Math.min(hi,v)):d;
  H.push({hp:HL.hp,px:cl(m&&m.x,-b[0],b[0],c[0]),pz:cl(m&&m.z,b[1],b[2],c[1]),o:p,born:now,ls:now,n:0,x:0,y:40,z:0,yaw:Math.PI,tid:null,lockAt:0,seenAt:0,next:0,tx:0,tz:0,tv:0});bm(R,{t:'heli',id:p.id,k:'in'})}
function heliPath(R,h,ms){const a=ms/9000*Math.PI*2,s=(v,lo,hi)=>{const k=Math.max(0,Math.min(1,(v-lo)/(hi-lo)));return k*k*(3-2*k)},out=1-s(ms,0,HL.arrive);
  h.x=h.px+1.5*Math.cos(a);h.z=h.pz+.9*Math.sin(a)+45*out;h.y=HL.y+12*out+20*s(ms,HL.life-2000,HL.life)}
function heliSees(md,h,o){
  if(Math.hypot(o.x-h.x,o.z-h.z)>HL.range*(o.pkl&&o.pkl.g==='ghost'?HL.ghost:1))return false;   // غوست: ما تنكشف إلا من قريب
  return [[1.5,1,.45][o.st|0],[1,.65,.3][o.st|0]].some(y=>!wallBetween(md,[h.x,h.y+.3,h.z],[o.x,(o.y||0)+y,o.z]))}
function heliTick(R,md,now){
  for(const h of[...R.helis]){
    if(!R.on)return;const p=h.o,age=now-h.born;
    if(age>=HL.life||!p.im||!R.pl.includes(p)){R.helis.splice(R.helis.indexOf(h),1);bm(R,{t:'heli',id:p.id,k:'e'});continue}
    const dt=Math.min(.2,(now-h.ls)/1000);h.ls=now;heliPath(R,h,age);
    if(age>=HL.arrive){
      const foes=R.pl.filter(o=>o!==p&&o.im&&o.al&&!o.pr&&!o.gone&&!(R.teams&&o.t===p.t)),to=o=>Math.atan2(o.x-h.x,o.z-h.z);
      let tg=foes.find(o=>o.id===h.tid),seen=!!tg&&heliSees(md,h,tg);
      if(seen)h.seenAt=now;else if(!tg||now-h.seenAt>HL.keep){tg=null;h.tid=null}
      if(!tg){let best=HL.fov;
        for(const o of foes){const off=Math.abs(angW(to(o)-h.yaw));if(off<best&&now-(o.alAt||0)>=HL.safe&&heliSees(md,h,o)){best=off;tg=o}}
        if(tg){seen=true;h.tid=tg.id;h.lockAt=now+HL.lock;h.seenAt=now;h.tx=tg.x;h.tz=tg.z;h.tv=0}}
      if(!tg)h.yaw=angW(h.yaw+HL.sweep*dt);
      else{h.tv+=((Math.hypot(tg.x-h.tx,tg.z-h.tz)/Math.max(dt,.001))-h.tv)*Math.min(1,dt*6);h.tx=tg.x;h.tz=tg.z;
        const want=to(tg);h.yaw=angW(h.yaw+Math.max(-HL.turn*dt,Math.min(HL.turn*dt,angW(want-h.yaw))));
        if(seen&&now>=h.lockAt&&now>=h.next&&Math.abs(angW(want-h.yaw))<=HL.aim){
          h.next=now+HL.gap;const hit=Math.random()<(h.tv>HL.mv?HL.hitMv:HL.hit)?1:0;
          bm(R,{t:'heli',id:p.id,k:'f',v:tg.id,x:+tg.x.toFixed(2),y:+bodyY(tg).toFixed(2),z:+tg.z.toFixed(2),hit});
          if(hit){p.kw='heli';nade(R,p,tg,HL.dmg,now,'');p.kw=''}}}}
    if(R.on&&h.n++%2===0)bm(R,{t:'heli',id:p.id,k:'s',x:+h.x.toFixed(2),y:+h.y.toFixed(2),z:+h.z.toFixed(2),yw:+h.yaw.toFixed(3)})}}
function cruiseMsg(R,p,m,now){
  if(m.t==='cms'){if(p.al&&p.cm){p.cm=0;p.cmt=now}return}
  const el=now-(p.cmt||0);if(!p.cmt||el<1500||el>30000)return;   // يقبل حتى لو مات وهو يتحكم
  const x=+m.x,y=+m.y,z=+m.z;if(![x,y,z].every(Number.isFinite)||Math.abs(x)>200||Math.abs(z)>200||y<-3||y>40)return;
  p.cmt=0;bm(R,{t:'cmx',id:p.id,x,y,z},p);
  const ids=Array.isArray(m.hits)?[...new Set(m.hits)].slice(0,32):[];
  ids.sort((a,b)=>(a===p.id)-(b===p.id));   // أنا آخر واحد: قتلاتي تنحسب قبل موتي
  let kc=0;p.kw='cruise';
  for(const id of ids){
    const tg=R.pl.find(q=>q.id===id);if(!tg||!tg.im||!tg.al||tg.pr)continue;
    if(tg!==p&&R.teams&&tg.t===p.t)continue;
    if(Math.hypot(tg.x-x,tg.z-z)>CM.r+1.5||[bodyY(tg),(tg.y||0)+.34].every(h=>wallBetween(mapData(R.map),[x,y+.25,z],[tg.x,h,tg.z])))continue;   // ساتر: جدار أو سقف
    if(nade(R,p,tg,300,now,'x'))kc=1}
  p.kw='';if(kc)ggKill(R,p)}
function hurtLog(tg,p,d,now){if(!tg.dl||now-(tg.ld||0)>6000)tg.dl={};const e=tg.dl[p.id]||(tg.dl[p.id]={d:0,n:0});e.d+=d;e.n++}
function reviveLater(R,tg,t0,cam){
  const go=()=>{tg.skip=null;if(tg.R===R&&R.on&&R.t0===t0&&tg.im){tg.al=1;tg.alAt=Date.now();tg.hp=100;tg.ld=0;spHp(R,tg,100);tg.free=1;tg.am={};tg.fs={};tg.vb=0;tg.cr=0;tg.rlw=0;tg.st=0;tg.hist=[];gearRespawn(R,tg);bm(R,{t:'gc',id:tg.id});grReset(tg)}};
  const min=Date.now()+2500;clearTimeout(tg.rsT);tg.rsT=setTimeout(go,cam?4000:3000);
  tg.skip=cam?()=>{tg.skip=null;clearTimeout(tg.rsT);tg.rsT=setTimeout(go,Math.max(0,min-Date.now()))}:null}
function nade(R,p,tg,dmg,now,ty){   // يرجع 1 لو الضربة قتلت خصم (للسلّم بطور لعبة الأسلحة)
  if(p.pr||tg.pr||tg.gone||!Number.isFinite(dmg)||dmg<=0)return 0;const was=tg.al;nade0(R,p,tg,dmg,now,ty);return was&&!tg.al&&tg!==p?1:0}
function nade0(R,p,tg,dmg,now,ty){const t0=R.t0;   // ty: 'x' متفجرات (frag/mine) | 'f' نار (مولوتوف/حارقة) | بدون = ضرر عادي (اصطدام مباشر). السترة الواقية (vest) تنقص 40% من x و f
  if((ty==='x'||ty==='f')&&tg.pkl&&tg.pkl.r==='vest')dmg*=.6;
  hurtLog(tg,p,Math.min(dmg,hpNow(tg,now)),now);tg.hp=hpNow(tg,now)-dmg;tg.ld=now;tg.lb=p;spHp(R,tg,tg.hp);
  if(tg.hp<=0){tg.hp=0;tg.al=0;tg.sk=0;tg.skg=0;tg.hlg=0;tg.ug=0;tg.d++;if(tg!==p){p.k++;p.pts=(p.pts|0)+killPts(p);vulture(p,now);skKill(p)}grClear(R,tg);
    send(tg,{t:'hp',hp:0});if(tg!==p)send(p,{t:'hm',head:0,kill:1});
    const L=tg.dl&&tg.dl[p.id]||{};tg.dl=null;bm(R,{t:'die',id:tg.id,dm:Math.round(L.d||0),hn:L.n||0,by:tg===p?'':p.id,w:p.bot?p.bw:p.kw==='heli'?'heli':ty==='x'&&p.kw||'boom'});if(tg!==p)klCheck(R);
    reviveLater(R,tg,t0,p!==tg&&!tg.bot&&p.kw!=='heli'&&p.kw!=='cruise');}
  else{send(tg,{t:'hp',hp:Math.round(tg.hp)});if(tg!==p)send(p,{t:'hm',head:0,kill:0})}}
// ===== مرحلة ما قبل المباراة (pre): start(pre:1) -> كل جوال يحمّل الخريطة ويرسل rdy -> go {ord,fz,tm} -> تجميد fz ثانية -> live (لكل الجاهزين بنفس اللحظة)
// R.ph مرحلة الجولة: 0 لا جولة | 1 ننتظر rdy من الكل | 2 بعد go (تجميد) | 3 مباشر (الضرر شغال). p.pr = اللاعب ما وصله live بعد: لا يضرّ ولا يتضرر
// الخريطة تنحمّل بسرعة كل جوال، فما نبدأ إلا لما الكل يرسل rdy. اللاعب اللي تأخر (بعد آخر rdy) أكثر من PRE_WAIT نتجاهله: يبدأ الباقين بدونه، وإذا جهز يوصله live مباشرة
// PRE_MATCH=0 يعطّلها (السلوك القديم: start ثم الجولة تبدأ فوراً بدون pre). تعطّلها لو عندك عملاء قدام ما يرسلون rdy
const PRE=process.env.PRE_MATCH!=='0',FREEZE=Math.max(1,+process.env.FREEZE_SEC||10),PRE_WAIT=+process.env.PRE_WAIT_MS||40000,PRE_MAX=+process.env.PRE_MAX_MS||120000,PRE_STALL=15000,TP_GRACE=2000;
const clearTm=R=>{clearTimeout(R.timer);clearTimeout(R.pt);clearTimeout(R.lvt)};
const needPre=(R,p)=>R.on&&((R.ph>0&&R.ph<3)||p.pr)?1:0;   // يُرسل بـ resume ليرسل الجوال rdy من جديد
function preCheck(R){if(!R.on||R.ph!==1)return;const ms=R.pl.filter(x=>x.im);if(ms.length>=2&&ms.every(x=>x.rdy))startGo(R)}
function armPre(R,wait=PRE_WAIT){clearTimeout(R.pt);const t0=R.t0;
  R.pt=setTimeout(()=>{if(!R.on||R.t0!==t0||R.ph!==1)return;
    const ms=R.pl.filter(x=>x.im);if(ms.length<2)return;   // ما بقي أحد: out() ينهي الجولة
    const n=Date.now();if(n-R.t0<PRE_MAX&&ms.some(x=>!x.rdy&&!x.gone&&n-(x.ldT||0)<PRE_STALL)){armPre(R,2000);return}   // فيه جوال لسا يحمّل: ننتظره
    if(ms.some(x=>x.rdy)){startGo(R);return}                // اللي ما جهز نتجاهله
    if(Date.now()-R.t0<PRE_MAX){armPre(R);return}            // ولا أحد جهز: نمهلهم أكثر (تحميل بطيء)
    liveAll(R,true)},wait)}                              // ولا أحد أرسل rdy أبداً (عملاء قدام): تبدأ الجولة بدون تجميد
function sendGo(R,p,now){p.gst=now;p.tp=now+TP_GRACE;send(p,{t:'go',ord:R.ord,fz:Math.max(1,Math.ceil((R.tg+FREEZE*1000-now)/1000)),tm:Math.max(1,Math.round((R.tg+R.tm*1000-now)/1000))})}
// بوتات بس: ما أحد يرسل rdy، فننتظر المشاهدين يخلصون التحميل (نبضة ld كل 3ث) بدل PRE_WAIT كامل
function armBots(R,wait=4500){clearTimeout(R.pt);const t0=R.t0;
  R.pt=setTimeout(()=>{if(!R.on||R.t0!==t0||R.ph!==1)return;const n=Date.now();
    if(n-t0<PRE_MAX&&(R.sp||[]).some(x=>n-(x.ldT||0)<3800)){armBots(R,1500);return}
    startGo(R)},wait)}
function startGo(R){const t0=R.t0,now=Date.now();clearTimeout(R.pt);R.helis=[];(R.uavs||[]).forEach(u=>clearTimeout(u.tm));R.uavs=[];R.ph=2;R.tg=now;
  const ord=R.pl.filter(x=>x.im&&x.rdy).sort((a,b)=>a.s-b.s);R.ord=ord.map(x=>x.id);   // ترتيب ثابت (حسب المربع): الفريق الأول ثم الثاني. العملاء يحسبون مكانهم منه
  for(const x of ord){   // كل شي يتصفّر عند go: صحة، قتلات، نقاط، ذخيرة، قنابل
    x.go=1;x.gst=now;x.tp=now+TP_GRACE;x.hp=100;x.ld=0;x.al=1;x.k=0;x.d=0;x.pts=0;x.sk=0;x.skg=0;x.hl=0;x.hlg=0;x.ug=0;x.uv=0;x.alAt=0;x.cm=0;x.cmt=0;x.lh=0;x.am={};x.fs={};x.vb=0;x.cr=0;x.rlw=0;x.rk=null;
    x.gi=R.gg?{}:grStart(x);x.gl={};x.glt=0;x.lv=0;if(R.gg)x.wlk=[GG[0]];x.st=0;x.hist=[];x.gq=null;x.gu=0;x.gwin=GEAR_START;x.ls=now;x.tk=4;x.vio=0}
  const m=JSON.stringify({t:'go',ord:R.ord,fz:FREEZE,tm:R.tm});ord.forEach(x=>sendRaw(x,m));(R.sp||[]).forEach(x=>sendRaw(x,m));
  R.timer=setTimeout(()=>endRound(R),R.tm*1000);   // ساعة الجولة تبدأ من go (نفس ساعة العميل اللي تبدأ عند go وتشمل التجميد)
  R.lvt=setTimeout(()=>{if(R.on&&R.t0===t0&&R.ph===2)liveAll(R)},FREEZE*1000)}
function goLive(x,now,t){x.pr=0;x.am={};x.fs={};x.cr=0;x.vb=0;x.rlw=0;x.gwin=0;x.gu=now+GEAR_START+GEAR_LAG;x.gx=x.x;x.gz=x.z;
    if(x.go)sendRaw(x,t||'{"t":"live"}');else{x.tp=now+TP_GRACE;sendRaw(x,'{"t":"live","late":1}')}}   // ما وصله go: يختار رسبون فاضي
// live لكل الجاهزين بنفس اللحظة (حلقة واحدة متزامنة: ما أحد ينفك قبل أحد). fb = ما أحد أرسل rdy: نفكّ الكل
function liveAll(R,fb){const now=Date.now();R.ph=3;R.tl0=now;clearTimeout(R.pt);
  if(fb){R.tg=now;R.timer=setTimeout(()=>endRound(R),R.tm*1000)}
  const t=JSON.stringify({t:'live'});
  for(const x of R.pl)if(x.im&&(fb||x.rdy))goLive(x,now,t)}
function endRound(R){if(!R.on)return;R.on=0;R.helis=[];(R.uavs||[]).forEach(u=>clearTimeout(u.tm));R.uavs=[];clearTm(R);R.ph=0;
  if(R.gg&&!R.ggw&&timeUp(R)){const pm=R.pl.filter(p=>p.pm&&p.im);if(pm.length){const mx=Math.max(...pm.map(p=>p.lv|0)),top=pm.filter(p=>(p.lv|0)===mx);if(top.length===1&&mx>0)R.ggw=top[0]}}   // انتهى الوقت: الفائز أعلى درجة (لو واحد)
  if(R.tl0&&Date.now()-R.tl0>=20000)R.off&&recordRound(R,R.pl.filter(p=>p.pm));   // جولات أقصر من 20ث ما تُحسب (منع زرع الإحصائيات)
  const m={t:'end',teams:R.teams,gg:R.gg|0,win:R.ggw?R.ggw.id:'',rows:[...R.pl.filter(p=>p.pm).map(endRow),...(R.teams?R.quitRows||[]:[])]};R.quitRows=[];
  picsAll(R);
  (R.sp||[]).forEach(x=>send(x,m));
  R.pl.forEach(p=>{if(p.im)send(p,m);p.im=0;p.pm=0;p.rd=0;p.pkl=null;p.pr=0;p.rdy=0;p.go=0;p.tp=0});R.ggw=null;   // الكل يرجع للغرفة وكل واحد لازم يستعد من جديد
  if(R.off){R.off=0;R.pl=R.pl.filter(x=>!x.bot);[R.tm,R.kl]=R.keep;R.pl.forEach(x=>{if(x.keep){[x.s,x.t]=x.keep;x.keep=null}});lobby(R)}   // ترجع قيم الغرفة
  lobby(R)}
// لاعب طلع من الجولة (خروج للغرفة أو انقطع): نبلّغ اللي داخل القيم، وإذا ما بقي إلا واحد تنتهي بعد 3 ثواني
function out(R,p){if(!R.on||!p.im)return;grClear(R,p);p.im=0;p.rd=0;
  const over=()=>act(R).length<2||(!act(R).some(x=>!x.bot)&&!(R.sp||[]).length),rem=act(R).length,last=over()?1:0;
  bm(R,{t:'left',id:p.id,n:p.n,rem,last});if(R.ph===1)preCheck(R);   // اللي طلع كان آخر واحد ننتظره؟
  if(last){const t0=R.t0;setTimeout(()=>{if(R.on&&R.t0===t0&&over())endRound(R)},3000)}}
function leave(p){const R=p.R;if(!R)return;if(p.spec){if(R.ld===p)R.ld=null;R.sp=R.sp.filter(x=>x!==p);p.spec=0;p.R=null;
  if(!R.sp.length&&!R.pl.some(x=>!x.bot)){clearTm(R);clearTimeout(R.lqt);R.on=0;rooms.delete(R.code);return}   // ما بقي إلا بوتات: تنقفل الغرفة
  if(R.on&&!R.sp.length&&!act(R).some(x=>!x.bot))endRound(R);   // الجولة ما فيها إلا بوتات وما أحد يشاهد
  lobby(R);return}if(R.on&&p.pm){if(R.ph===3&&R.off)addRound(p,false,capK(R,Date.now()));(R.quitRows||(R.quitRows=[])).push(endRow(p));p.pm=0}   // الخروج قبل live ما يُحسب خسارة
  out(R,p);p.R=null;R.pl=R.pl.filter(x=>x!==p);if(R.ld===p)R.ld=null;
  if(!R.pl.some(x=>!x.bot)&&!(R.sp||[]).length)R.pl=[];   // ما بقي إلا بوتات: تنقفل الغرفة
  if(!R.pl.length&&R.ld&&(R.sp||[]).includes(R.ld)){const L=R.ld;R.sp=R.sp.filter(x=>x!==L);L.spec=0;L.s=pickSlot(R);L.t=L.s<PER?0:1;L.rd=0;L.im=0;L.pm=0;R.pl.push(L)}   // الليدر كان يشاهد وآخر لاعب طلع: يرجع يلعب بدل ما تنقفل الغرفة
  if(!R.pl.length){clearTm(R);clearTimeout(R.lqt);R.on=0;rooms.delete(R.code);(R.sp||[]).forEach(x=>{send(x,{t:'kicked'});x.spec=0;x.R=null});return}
  lobby(R)}
// ===== إعادة الاتصال: join مع rj:1 + نفس code وuid يستبدل مكانك القديم (نفس الكائن: صحة/ذخيرة/قتلات/مربع) بدل لاعب جديد
const GRACE=60000;   // مهلة إبقاء اللاعب المنقطع داخل الجولة قبل ما نطلّعه
const ghostOf=m=>{const T=m.code&&rooms.get(String(m.code)),uk=cleanU(m.uid);return !!(T&&uk&&[...T.pl,...(T.sp||[])].some(x=>x.uk===uk&&x.gone))};
function resume(np,m){
  const uk=cleanU(m.uid);if(!uk||!m.code)return null;
  const T=rooms.get(String(m.code));if(!T)return null;
  const o=T.pl.find(x=>x.uk===uk&&x!==np)||(T.sp||[]).find(x=>x.uk===uk&&x!==np);if(!o)return null;
  const ows=o.ws;clearTimeout(o.gone);o.gone=null;
  o.ws=np.ws;o.mc=0;o.seen={};o.v=np.v;o.sq=[];
  if(typeof m.g==='string'){clearTimeout(o.avt);o.a=cleanA(m.a);setG(o,cleanG(m.g))}   // الأفتار الأحدث من الجهاز (كان يبقى القديم بعد إعادة الاتصال)
  if(ows&&ows!==np.ws){try{ows.terminate()}catch(e){}}   // الاتصال القديم الميت (ما يسبب leave لأن p.ws صار غيره)
  const now=Date.now();o.ls=now;o.act=now;o.tk=4;o.vio=0;   // دلو السرعة يتعبّى (بدون free حتى ما يرجّعه فحص نقاط الظهور)
  settleReload(o,now,o.rlw);const am={};   // الذخيرة الباقية عند السيرفر: [المخزن، الاحتياط]
  if(o.al&&!T.op)for(const w of new Set([...Object.keys(o.am||{}),...Object.keys(o.fs||{})])){const m0=(o.am||{})[w]??WM[w].mag;am[w]=[m0,Math.max(0,shotCap(o,w)-(((o.fs||{})[w])|0)-m0)]}
  send(o,{t:'joined',id:o.id,rj:1,on:T.on?1:0,im:o.im?1:0,al:o.al?1:0,hp:Math.round(hpNow(o,now)),k:o.k|0,d:o.d|0});
  lobby(T);
  if(o.spec)specSync(T,o);
  sendPics(T,o);
  if(T.on&&o.im)send(o,{t:'resume',map:T.map,tm:T.tm,teams:T.teams,gg:T.gg|0,op:T.op|0,kl:T.gg?0:(T.kl|0),qs:teamScore(T,[]),lv:o.lv|0,st:{p:o.sk|0,cm:o.cm?1:0,hl:o.hl?1:0,gc:o.skg?1:0,gh:o.hlg?1:0,uv:o.uv?1:0,gu:o.ug?1:0,...(o.al&&!o.free?{x:+o.x.toFixed(2),z:+o.z.toFixed(2)}:{}),...(o.wlk&&!T.gg?{wl:o.wlk}:{})},am,gi:o.al&&!T.op&&!T.gg?o.gi:undefined,w:T.gg?GG[o.lv|0]:undefined,lad:T.gg?GG:undefined,pl:info(T).map((q,i)=>({...q,out:T.pl[i].im?0:1,k:T.pl[i].k|0,d:T.pl[i].d|0,hp:T.pl[i].al?Math.round(hpNow(T.pl[i],now)):0})),left:T.tg?Math.max(0,Math.round((T.tg+T.tm*1000-now)/1000)):T.tm,...(needPre(T,o)?{pre:1}:{})});
  sendStats(o);return o}
// تعبئة معلّقة: لو خلص وقتها تنطبّق، ولو اللاعب استخدم سلاح ثاني قبلها تنلغي (مثل العميل)
function settleReload(p,now,w){const r=p.rlw;if(!r)return;
  if(now>=p.rlt){(p.am||(p.am={}))[r]=WM[r].mag;p.rlw=0}else if(w!==r)p.rlw=0}
function handle(p,m){
  const now=Date.now(),R=p.R,t0=R&&R.t0;
  if(m.t!=='pg')p.act=now;
  if(m.t==='pg'){if(typeof m.c==='number')send(p,{t:'pg',c:m.c});return}
  if(m.t==='join'){
    if(R)return;if(!joinOK(p.ip,now))return send(p,{t:'err',m:'محاولات كثيرة، انتظر قليلاً'});p.n=cleanN(m.n)||'لاعب';p.a=cleanA(m.a);setG(p,cleanG(m.g));p.sk=cleanS(m.sk);p.pk=cleanPk(m.pk);p.wl=cleanWl(m.wl);p.wlk=null;p.uk=cleanU(m.uid);
    let T,asSpec=0;
    if(m.code){if(codeBlocked(p.ip))return send(p,{t:'err',m:'محاولات كثيرة، انتظر قليلاً'});T=rooms.get(String(m.code));if(!T){codeFail(p.ip);return send(p,{t:'err',m:'الغرفة غير موجودة'})}
      if(!T.on&&T.pl.length>=MAXP){const i=T.pl.map(x=>!!x.bot).lastIndexOf(true);if(i>=0)T.pl.splice(i,1)}
      if(T.pl.length>=MAXP||T.on){if(m.rj||(T.sp||[]).length>=SPMAX)return send(p,{t:'err',m:'الغرفة ممتلئة أو بدأت اللعب',rj:m.rj?1:0});asSpec=1}}
    else{if(rooms.size>=MAXROOMS)return send(p,{t:'err',m:'السيرفر ممتلئ'});let c;do{c=String(crypto.randomInt(10000,100000))}while(rooms.has(c));
      T={code:c,pl:[],teams:1,gg:0,op:0,kl:0,map:'train',on:0,tm:120,timer:null,t0:0};rooms.set(c,T)}
    if(p.uk&&(T.pl.some(x=>x.uk===p.uk)||(T.sp||[]).some(x=>x.uk===p.uk))){if(!T.pl.length)rooms.delete(T.code);return send(p,{t:'err',m:'حسابك داخل الغرفة بالفعل'})}
    if(asSpec){const u=new Set((T.sp||[]).map(x=>x.si));let si=0;while(u.has(si))si++;   // أول مكان مشاهدة فاضي
      p.R=T;p.spec=1;p.si=si;p.rd=0;p.im=0;p.pm=0;(T.sp||(T.sp=[])).push(p);
      send(p,{t:'joined',id:p.id});lobby(T);specSync(T,p);
      if(REMOTE)loadRec(p).then(()=>{if(p.R)sendStats(p)});else sendStats(p);return}
    p.s=pickSlot(T);p.t=p.s<PER?0:1;p.rd=0;p.im=0;p.pm=0;p.R=T;T.pl.push(p);
    send(p,{t:'joined',id:p.id});lobby(T);
    if(REMOTE)loadRec(p).then(()=>{if(p.R)sendStats(p)});else sendStats(p);return}
  if(!R)return;
  // تغيير الصورة أو الاسم (يتحدث عند الكل في الغرفة)
  if(m.t==='gclr'){   // التطبيق انقفل ورجع: الجوال ما عاد يعرف ألغامه، فنشيلها ونرجّعها لمخزونه
    if(!R.on||!p.im||!p.gl||thr(p,'gclr',1000,now))return;const n=Object.values(p.gl).filter(g=>g.k==='mine'&&!g.done).length;
    if(p.gi&&n&&!R.op)p.gi.mine=(p.gi.mine|0)+n;p.gl={};bm(R,{t:'gc',id:p.id});send(p,{t:'gst',gi:p.gi||{}});return}
  if(m.t==='chat'){   // شات الجولة: السيرفر هو اللي يحدد مين يستلم
    if(!R.on||typeof m.text!=='string'||thr(p,'chat',1000,now))return;
    if(!linkLim(p.uk||p.id,'C',20,60000))return;
    const t=m.text.replace(/[\u0000-\u001f\u202a-\u202e\u2066-\u2069]/g,' ').trim().slice(0,100);if(!t)return;
    const all=!R.teams||!!p.spec||m.all===true;
    const mate=q=>q===p||(!!R.teams&&!p.spec&&!q.spec&&q.t===p.t);
    for(const q of[...R.pl.filter(x=>x.im&&!x.bot),...(R.sp||[])])if(all||mate(q))send(q,{t:'chat',id:p.id,n:p.n,text:t,all:all?1:0,mate:mate(q)?1:0});
    return}
  if(m.t==='rtc'){if(typeof m.to!=='string'||!m.d||typeof m.d!=='object'||Array.isArray(m.d)||!Object.keys(m.d).every(k=>RTC_K[k]&&typeof m.d[k]===RTC_K[k]))return;const tg=R.pl.find(x=>x.id===m.to)||(R.sp||[]).find(x=>x.id===m.to);if(!tg||tg===p||(R.on&&(p.spec||tg.spec))||thr(p,'rtc:'+tg.id,25,now))return;   // حد الرسائل لكل هدف (كان واحد لكل المرسل فيقطع الصوت عند 8 لاعبين)
    if(p.vm&&m.d.v!==undefined)return;   // الليدر كاتم صوته: ما يوصل منه أي صوت
    const sd=JSON.stringify(m.d);if(sd.length>3000||!bud(p,'rb',sd.length,now,RTC_OUT)||!bud(tg,'ri',sd.length,now,RTC_IN))return;send(tg,{t:'rtc',from:p.id,d:m.d});return}
  if(m.t==='av'){clearTimeout(p.avt);const ap=()=>{if(!p.R)return;p.a=cleanA(m.a);setG(p,cleanG(m.g));if(!p.R.on)lobby(p.R)};if(thr(p,'av',1000,now))p.avt=setTimeout(ap,1000);else ap();return}   // تغيير سريع ما ينرمي: يتطبق آخر واحد
  if(m.t==='wl'){if(R.on)return;p.wl=cleanWl(m.wl);lobby(R);return}   // تجهيز الأسلحة: بس بالغرفة قبل الجولة
  if(m.t==='pk'){if(thr(p,'pk',300,now))return;if(R.on)return;p.pk=cleanPk(m.pk);lobby(R);return}   // تغيير البيركات: بس بالغرفة قبل الجولة (أثناء الجولة مرفوض)
  if(m.t==='sk'){if(thr(p,'sk',300,now))return;p.sk=cleanS(m.sk);if(!R.on)lobby(R);return}   // تغيير السكن (يظهر عند الباقين بالجولة الجاية)
  // ===== المشاهدين: خارج R.pl (ما ينحسبون بأي شي)، يستقبلون بس
  if(p.R&&p.spec&&!(LD(p.R)===p&&LDMSG.has(m.t))){const S=p.R;if(m.t==='slot'&&!S.on&&S.pl.length<MAXP){S.sp=S.sp.filter(x=>x!==p);p.spec=0;p.s=(Number.isInteger(m.s)&&m.s>=0&&m.s<MAXP&&!S.pl.some(x=>x.s===m.s))?m.s:pickSlot(S);p.t=p.s<PER?0:1;p.rd=0;p.im=0;p.pm=0;S.pl.push(p);lobby(S)}
    else if(m.t==='spec'&&!S.sp.some(x=>x.si===(m.i|0))&&m.i>=0&&m.i<SPMAX){p.si=m.i|0;lobby(S)}
    else if(m.t==='ld')p.ldT=now;return}
  if(m.t==='spec'){const S=p.R,i=m.i|0;if(!S||S.on||i<0||i>=SPMAX||(S.sp||[]).some(x=>x.si===i))return;
    if(LD(S)===p){if(S.pl.length<2)return send(p,{t:'warn',m:'لازم يكون فيه لاعب ثاني بالغرفة قبل ما تصير مشاهد'});S.ld=p}   // الليدر يبقى ليدر وهو مشاهد
    S.pl=S.pl.filter(x=>x!==p);(S.sp||(S.sp=[])).push(p);p.spec=1;p.si=i;p.rd=0;lobby(S);return}
  if(m.t==='nm'){if(thr(p,'nm',1000,now))return;const n=cleanN(m.n);if(n){p.n=n;if(!R.on)lobby(R)}return}
  // ينتقل لمربع فاضي (والصف يحدد الفريق)
  if(m.t==='slot'&&!R.on){if(thr(p,'slot',300,now))return;if(!Number.isInteger(m.s)||m.s<0||m.s>=MAXP||R.pl.some(x=>x.s===m.s))return;p.s=m.s;p.t=m.s<PER?0:1;lobby(R);return}
  // الليدر يطرد لاعب (مو نفسه) إذا هو مو داخل جولة شغالة
  if(m.t==='kick'&&LD(R)===p){const tg=R.pl.find(x=>x.id===m.id)||(R.sp||[]).find(x=>x.id===m.id);if(!tg||tg===p||(R.on&&tg.im))return;send(tg,{t:'kicked'});leave(tg);try{tg.ws.close()}catch(e){}return}
  // الليدر يكتم/يفك كتم صوت لاعب أو مشاهد (مو نفسه): السيرفر يوقف صوته، واللاعب يشوف الإشعار من حالة vm بالـlobby
  if(m.t==='vmute'&&LD(R)===p){if(thr(p,'vmute',300,now))return;const tg=R.pl.find(x=>x.id===m.id)||(R.sp||[]).find(x=>x.id===m.id);if(!tg||tg===p)return;tg.vm=m.on?1:0;lobbyNow(R);return}
  // الليدر ينقل القيادة للاعب (مو مشاهد) قبل بداية الجولة: الليدر هو أول واحد بـR.pl
  if(m.t==='lead'&&LD(R)===p&&!R.on){if(thr(p,'lead',500,now))return;const tg=R.pl.find(x=>x.id===m.id);if(!tg||tg===p||tg.bot)return;R.pl=[tg,...R.pl.filter(x=>x!==tg)];R.ld=tg;p.rd=0;tg.rd=0;lobbyNow(R);return}
  if(m.t==='mode'&&!R.on&&LD(R)===p&&!R.gg){R.teams^=1;lobby(R);return}
  if(m.t==='ready'&&!R.on&&LD(R)!==p){if(thr(p,'rd',300,now))return;p.rd=p.rd?0:1;lobby(R);return}
  if(m.t==='cfg'&&!R.on&&LD(R)===p){
    if(validMap(m.map))R.map=m.map;
    if(+m.tm)R.tm=Math.max(30,Math.min(7200,+m.tm));   // الوقت: من 30ث إلى 120 دقيقة، والزيادة/النقص يُقصّ للحد
    if(m.kl!=null){const k=Math.floor(+m.kl);R.kl=Number.isFinite(k)&&k>0?Math.max(1,Math.min(KL_MAX,k)):0}   // 0/فاضي = بدون حد
    if(m.gg!=null){R.gg=m.gg?1:0;if(R.gg){R.teams=0;R.op=0}}   // طور لعبة الأسلحة: فردي دائماً (ويلغي الوضع المفتوح)
    if(m.op!=null){R.op=m.op&&!R.gg?1:0}   // الوضع المفتوح: ذخيرة وقنابل بلا نهاية + العتاد يتغير بأي وقت
    lobby(R);return}
  // خروج من القيم الشغال إلى الغرفة (يبقى في الغرفة)
  if(m.t==='quit'){if(R.on&&p.im){out(R,p);lobby(R)}return}
  if(m.t==='bot'&&LD(R)===p&&!R.on){if(!thr(p,'bot',200,now))addBot(R,m.d|0);return}
  if(m.t==='botgun'&&LD(R)===p&&!R.on){const b=R.pl.find(x=>x.bot&&x.id===m.id);if(b&&(m.w==='rnd'||BOT_GUNS.includes(m.w))){b.bg=m.w;lobby(R)}return}
  if(m.t==='botteam'&&LD(R)===p&&!R.on){const b=R.pl.find(x=>x.bot&&x.id===m.id);if(b&&R.teams&&!thr(p,'botteam',200,now)){   // انقل البوت للفريق الثاني
    const r=b.s<PER?1:0;for(let i=r*PER;i<(r+1)*PER;i++)if(!R.pl.some(x=>x.s===i)){b.s=i;b.t=r;lobby(R);break}}return}
  if(m.t==='botlv'&&LD(R)===p&&!R.on){const b=R.pl.find(x=>x.bot&&x.id===m.id),d=m.d|0;if(b&&BOT_LV[d]){b.bot=d;b.n=`بوت ${b.bi} (${BOT_LV[d].n})`;lobby(R)}return}
  if(m.t==='go'&&LD(R)===p&&!R.on){
    if(m.gg!=null)R.gg=m.gg?1:0;if(R.gg){R.teams=0;R.op=0}
    if(m.op!=null)R.op=m.op&&!R.gg?1:0;
    const off=m.off?1:0;if(off){R.gg=0;R.op=0}
    if(!off&&R.pl.length<2)return send(p,{t:'warn',m:p.spec?'تحتاج لاعبين اثنين على الأقل ضد بعض (انت مشاهد)':'تحتاج لاعبين اثنين على الأقل'});
    const hn=R.pl.filter(x=>!x.bot).length;if(off&&hn>OFF_HUMANS)return send(p,{t:'warn',m:`المباراة الجماعية أقصاها ${OFF_HUMANS} لاعبين (أنتم ${hn}). العبوا في روم`});
    const nr=R.pl.filter(x=>x!==p&&!x.bot&&!x.rd).map(x=>x.n);if(nr.length)return bcast(R,{t:'nr',n:nr});   // كل ضغطة: الكل يشوف مين مو جاهز
    if(!off&&R.teams&&!(R.pl.some(x=>x.s<PER)&&R.pl.some(x=>x.s>=PER)))return send(p,{t:'warn',m:'لازم يكون لاعب واحد على الأقل بكل فريق'});
    if(validMap(m.map))R.map=m.map;
    R.off=off;if(off)offBots(R);
    if(off){R.keep=[R.tm,R.kl];R.tm=R.teams?OFF_TTM:OFF_TM;R.kl=R.teams?OFF_TKL:OFF_KL}else R.tm=Math.max(30,Math.min(7200,+m.tm||R.tm||120));
    R.on=1;R.t0=now;R.helis=[];(R.uavs||[]).forEach(u=>clearTimeout(u.tm));R.uavs=[];R.quitRows=[];
    R.pl.forEach(x=>{x.hp=100;x.ld=0;x.al=1;x.k=0;x.d=0;x.pts=0;x.sk=0;x.skg=0;x.hl=0;x.hlg=0;x.ug=0;x.uv=0;x.alAt=0;x.cm=0;x.cmt=0;x.free=1;x.lh=0;x.im=1;x.pm=1;x.rd=0;x.post=null;x.dodge=null;x.pause=0;x.burst=0;x.rcP=0;x.rcY=0;x.am={};x.fs={};x.vb=0;x.cr=0;x.rlw=0;x.pkl=Object.assign({},x.pk);x.wlk=x.wl?x.wl.slice():null;x.gi=R.gg?{}:grStart(x);x.lv=0;if(R.gg)x.wlk=[GG[0]];x.gl={};x.glt=0;x.st=0;x.hist=[];x.gq=null;x.gu=0;x.gwin=GEAR_START;x.pr=PRE&&!x.bot?1:0;x.rdy=x.bot?1:0;x.go=0;x.tp=0});   // بيركات الجولة تتجمّد هنا
    R.ph=PRE?1:3;R.tg=PRE?0:now;R.tl0=PRE?0:now;R.ord=null;
    picsAll(R);bcast(R,{t:'start',map:R.map,tm:R.tm,kl:R.gg?0:(R.kl|0),teams:R.teams,gg:R.gg|0,op:R.op|0,lad:R.gg?GG:undefined,pl:info(R),...(PRE?{pre:1}:{})});
    if(PRE){if(R.pl.some(x=>!x.bot))armPre(R);else armBots(R)}else R.timer=setTimeout(()=>endRound(R),R.tm*1000);return}
  if(!R.on||!p.im)return;
  // قبل live: لا ضرر ولا قنابل ولا صواريخ (العميل ما يرسلها أصلاً، وهذا حماية من الغش)، وطلقات التجربة ما تقفل مهلة تبديل العتاد
  if(p.pr&&(m.t==='hit'||m.t==='rk'||m.t==='rb'||m.t==='cms'||m.t==='cmb'||m.t==='hcall'||m.t==='uavcall'||m.t==='uavhit'||m.t==='gr'||m.t==='gh'||m.t==='gb'||m.t==='gf'||m.t==='gs'))return;
  if(!p.pr&&p.al&&(m.t==='hit'||m.t==='rk'||m.t==='gr'||(m.t==='fx'&&m.k==='shot')))gearLock(p);
  // rdy: جوال هذا اللاعب حمّل الخريطة وجاهز. مرحلة 1: نسجّله ونبدأ لما الكل يجهز. بعد go: اللي بالقائمة ويرسل rdy ثاني (ضاع عنده go) نعيد له go، واللي تأخر ينتظر live الجماعي. بعد live: يوصله live مباشرة
  if(m.t==='ld'){if(R.ph===1&&!p.rdy)p.ldT=now;return}   // نبضة: الجوال لسا يحمّل
  if(m.t==='rdy'){if(!PRE||thr(p,'rdy',250,now))return;
    if(R.ph===1){if(!p.rdy){p.rdy=1;armPre(R);preCheck(R)}}
    else if(R.ph===2){p.rdy=1;if(p.go&&now-(p.gst||0)>1500)sendGo(R,p,now)}
    else if(R.ph===3){p.rdy=1;if(p.pr)goLive(p,now);else send(p,{t:'live'})}
    return}
  if(m.t==='gear'){if(R.gg||thr(p,'gear',150,now))return;
    if(m.cancel){p.gq=null;return}
    const wl=cleanWl(m.wl),n=m.n|0;if(!wl||wl.length!==2||n<0||n>9)return;
    const g={n,wl,pk:cleanPk(m.pk),sk:cleanS(m.sk)};
    if(R.op||gearOpen(p,now)){p.gq=null;gearApply(R,p,g);grReset(p,1)}else{p.gq=g;send(p,{t:'gear',n,q:1})}
    return}
  if(m.t==='s'&&p.al){
    let{x,z,yw,pt,st}=m;if(![x,z,yw,pt].every(Number.isFinite))return;
    const ts=Number.isFinite(m.ts)?Math.max(0,Math.min(2147483647,Math.floor(m.ts))):0;   // ساعة المرسل (مللي ثانية): تُمرَّر كما هي لتنعيم حركة اللاعبين عند المستقبل
    {const mdE=mapData(R.map),EX=mdE&&mdE.ext||1500;yw=Math.max(-1e3,Math.min(1e3,yw));pt=Math.max(-1e3,Math.min(1e3,pt));x=Math.max(-EX,Math.min(EX,x));z=Math.max(-EX,Math.min(EX,z))}   // حدود العالم + منع أرقام ضخمة
    let y=Number.isFinite(m.y)?Math.max(0,Math.min(30,m.y)):0;
    // بعد go الجوال ينقل نفسه لنقطة الظهور المحسوبة عنده من ord: نقبل بس نقاط الظهور الحقيقية (بدون فحص سرعة/جدران)، ونتجاهل المواقع القديمة اللي كانت بالطريق
    if(p.tp>now){const md=spMd(R,mapData(R.map));let ok=1;
      if(md&&md.sp.length){ok=0;for(const q of md.sp)if(Math.hypot(q[0]-x,q[1]-z)<=SPAWN_R){ok=1;break}}
      if(!ok)return;
      p.free=0;p.x=x;p.z=z;p.y=y;p.ls=now;p.tk=4;p.vio=0;p.st=0;p.hist=[{t:now,x,z,st:0}];
      sendS(R,{t:'s',id:p.id,x:+x.toFixed(2),z:+z.toFixed(2),y:+y.toFixed(2),yw,pt,st:0,ts,hp:Math.round(hpNow(p,now))},p);return}
    // التجميد قبل live: ممنوع التحرك أكثر من 1.5م عن نقطة الظهور (قبل هذا الفحص الحركة كانت مسموحة)
    if(R.ph===2&&p.go&&p.pr&&!p.free&&p.tp<=now&&Math.hypot(x-p.x,z-p.z)>1.5){send(p,{t:'fix',x:+p.x.toFixed(2),z:+p.z.toFixed(2)});return}
    let fix=0;
    // أول موقع بعد الظهور/بداية الجولة لازم يكون قرب نقطة ظهور حقيقية (لو بيانات الخريطة موجودة) وإلا نرجّعه لأقرب وحدة
    if(p.free){const md=spMd(R,mapData(R.map));if(md&&md.sp.length){let bd=1e9,bx=0,bz=0;for(const q of md.sp){const d=Math.hypot(q[0]-x,q[1]-z);if(d<bd){bd=d;bx=q[0];bz=q[1]}}if(bd>SPAWN_R){x=bx;z=bz;fix=1}}}
    else{const dv=Math.min((now-p.ls)/1000,1),up=(p.y||0)+1.2+8*dv;if(y>up){y=up;p.vio=(p.vio||0)+1}}   // حد لسرعة الصعود (القفز/السلالم أقل بكثير من 10م/ث)
    if(!p.free){
      // دلو سرعة: أقصى سرعة في اللعبة 6.3 م/ث، نسمح بـ7.6 مع تجميع حتى 4 متر (للتأخير). أي زيادة تتقصّ وتتراكم كمخالفة
      const dt=Math.min((now-p.ls)/1000,1);p.tk=Math.min(4,(p.tk==null?4:p.tk)+dt*7.6);
      p.vio=Math.max(0,(p.vio||0)-dt*1.5);
      let d=Math.hypot(x-p.x,z-p.z);
      if(d>p.tk){const k=p.tk/d;p.vio+=d-p.tk;x=p.x+(x-p.x)*k;z=p.z+(z-p.z)*k;d=p.tk}
      p.tk-=d;
      if(p.vio>3&&now-(p.fixT||0)>400){fix=1;p.vio=0;p.fixT=now}
    }else p.tk=4;
    if(!p.free&&MOVE_WALLS&&wallBetween(mapData(R.map),[p.x,(p.y||0)+.5,p.z],[x,y+.5,z])){x=p.x;z=p.z;y=p.y||0;p.vio=(p.vio||0)+1;if(p.vio>2&&now-(p.fixT||0)>400){fix=1;p.fixT=now;p.vio=0}}   // ما يخترق جدار
    // كشف التحليق: أكثر من 2.5ث فوق أعلى سطح تحته بدون نزول = يُنزَّل للأرض (يعمل فقط لو بيانات الخريطة موجودة)
    if(p.free)p.air=0;else if(FLY_CHECK){const md=mapData(R.map);if(md&&md.b.length){const gy=groundY(md,x,z,y);
      if(y>gy+.9){if(!p.air)p.air=now;else if(now-p.air>2500&&!(y<(p.y||0)-.05)){y=gy;p.air=0;p.vio=(p.vio||0)+2;fix=1;p.fixT=now}}else p.air=0}}
    if(p.free){if(p.gwin>0&&!p.pr){p.gu=now+p.gwin+GEAR_LAG;p.gwin=0;p.gx=x;p.gz=z}}
    else if(now<(p.gu||0)&&Math.hypot(x-p.gx,z-p.gz)>GEAR_MOVE)p.gu=0;
    p.free=0;p.x=x;p.z=z;p.y=y;p.ls=now;st=cleanSt(st);p.st=st;
    const hs=p.hist||(p.hist=[]);hs.push({t:now,x,z,st});while(hs.length>2&&now-hs[0].t>1200)hs.shift();
    if(fix)send(p,{t:'fix',x:+x.toFixed(2),z:+z.toFixed(2)});   // يرجّع الغشاش لمكانه الحقيقي
    sendS(R,{t:'s',id:p.id,x:+x.toFixed(2),z:+z.toFixed(2),y:+y.toFixed(2),yw,pt,st,ts,hp:Math.round(hpNow(p,now))},p);return}
  // أصوات اللاعب (طلقة/قفز/نزول/تعبئة): السيرفر يمرّرها للباقي بمكانه الحقيقي المعروف عنده
  if(m.t==='skip'){if(p.skip)p.skip();return}
  if(m.t==='cw'){if(typeof m.w!=='string'||!has(WP,m.w))return;settleReload(p,now,m.w);if(thr(p,'cw',80,now))return;p.cw=m.w;bm(R,{t:'cw',id:p.id,w:m.w},p);return}
  // ذخيرة اللاعب: للمشاهدين بس (الخصوم ما يوصلهم شي)
  if(m.t==='am'){if(!p.al||typeof m.w!=='string'||!has(WP,m.w)||thr(p,'am',60,now))return;specAm(R,p.id,m.w,m.a|0,m.r|0);return}
  if(m.t==='fx'&&p.al){
    if(!FXK.includes(m.k))return;
    if(m.k==='shot'||m.k==='reload'||m.k==='shell'){const w=has(WM,m.w)?m.w:'ar',Wm=WM[w],am=p.am||(p.am={}),sg=!!(WP[w]&&WP[w].pel);
      // الشوتقن يعبّي خرطوشة خرطوشة: كل خرطوشة تدخل (fx 'shell' من العميل) تزيد المخزن عند السيرفر، وما فيه قفل تعبئة (الرمي في نص التعبئة يشتغل بالخرطوش اللي دخل)
      settleReload(p,now,w);
      if(m.k==='shell'){if(sg&&now-(p.rsl||0)>=(Wm.st||.4)*600){p.rsl=now;const l=am[w]==null?Wm.mag:am[w];am[w]=Math.min(Wm.mag,l+1)}return}
      if(m.k==='reload'){if(!sg&&!p.rlw){p.rlw=w;p.rlt=now+Wm.rl*850}}
      else{const left=am[w]==null?Wm.mag:am[w];
        if(!(p.rlw===w&&now<p.rlt)&&left>0&&(R.gg||R.op||Wm.mag>=9999||((p.fs||(p.fs={}))[w]|0)<shotCap(p,w))){if(!R.op)am[w]=left-1;(p.fs||(p.fs={}))[w]=((p.fs||{})[w]|0)+1;if(sg){p.sb=WP[w].pel;p.sbw=w;p.sbt=now}else p.cr=Math.min(10,(p.cr||0)+1)}}}
    const w=has(WP,m.w)?m.w:'ar',gap=m.k==='shot'?60000/WP[w].rpm*.5:120;
    p.fxl=p.fxl||{};if(m.k==='shot')p.sht=now;if(now-(p.fxl[m.k]||0)<gap)return;p.fxl[m.k]=now;
    bm(R,{t:'fx',id:p.id,k:m.k,w,x:+p.x.toFixed(2),z:+p.z.toFixed(2),y:+(p.y||0).toFixed(2)},p);return}
  // رمي قنبلة: السيرفر يتأكد من المخزون ومن أن نقطة الرمي قريبة من مكانك، ثم يبلّغ الباقين ليحاكوا الطيران
  if(m.t==='gr'&&p.al&&!R.gg){
    const G=has(GR,m.k)?GR[m.k]:null;if(!G||!p.gi||!(R.op||p.gi[m.k]>0))return;
    const gid=m.gid|0;if(gid<=0||(p.gl&&p.gl[gid]))return;
    if(now-(p.glt||0)<400)return;
    const v=[m.x,m.y,m.z,m.vx,m.vy,m.vz];if(!v.every(Number.isFinite))return;
    if(Math.hypot(m.vx,m.vy,m.vz)>G.spd+2.6||Math.hypot(m.x-p.x,m.z-p.z)>4||m.y<-1||m.y>30)return;
    if(m.y<(p.y||0)-.5||m.y>(p.y||0)+2.4)return;      // نقطة الرمي لازم تكون عند يد اللاعب (عين واقف 1.6م + قفزة) مو بارتفاع مزوّر: الارتفاع يطوّل زمن الطيران ويزيد المدى
    p.glt=now;if(!R.op)p.gi[m.k]--;p.gl=p.gl||{};
    for(const k of Object.keys(p.gl))if(now-p.gl[k].t>(GR[p.gl[k].k].life||0)+20000)delete p.gl[k];
    const vh=Math.hypot(m.vx,m.vz),tl=(m.vy+Math.sqrt(m.vy*m.vy+19.6*Math.max(0,m.y-.045)))/9.8;
    p.gl[gid]={k:m.k,t:now,x:m.x,y:m.y,z:m.z,vx:m.vx,vz:m.vz,vh,tl,Lf:vh*tl,ym:m.y+(m.vy>0?m.vy*m.vy/19.6:0)};
    bm(R,{t:'gr',id:p.id,gid,k:m.k,x:+m.x.toFixed(2),y:+m.y.toFixed(2),z:+m.z.toFixed(2),vx:+m.vx.toFixed(2),vy:+m.vy.toFixed(2),vz:+m.vz.toFixed(2)},p);return}
  // اصطدام قنبلة في الجو بجسم لاعب: ترتد وتدمجه 15 (غير ضرر انفجارها). الرامي يبلّغ، والسيرفر يتحقق: القنبلة له وما انفجرت وما هي mine،
  // والهدف خصم حي، ولكل قنبلة ضربة وحدة على كل هدف، وبعده عن نقطة الرمي ما يتعدى اللي تقطعه القنبلة بالوقت اللي مضى
  if(m.t==='gh'){
    const g=p.gl&&p.gl[m.gid|0];if(!g||g.done)return;const G=GR[g.k];if(!G||g.k==='mine')return;
    const el=now-g.t;if(el<0||el>G.fuse+500)return;
    const tg=R.pl.find(x=>x.id===m.id);if(!tg||tg===p||!tg.im||!tg.al||tg.pr)return;
    if(R.teams&&tg.t===p.t)return;
    g.dh=g.dh||{};if(g.dh[tg.id])return;
    if(Math.hypot(tg.x-g.x,tg.z-g.z)>Math.min(grReach(g,G),g.vh*(el/1000+.3)+2.5))return;
    g.dh[tg.id]=1;nade(R,p,tg,DIRECT_HIT,now);return}
  // انفجار قنبلتي: الرامي يرسل مكان الانفجار وقائمة من يطالهم (مع خط رؤية)، والسيرفر يعيد حساب المسافة من أماكنهم عنده
  // طلقة خصم على لغم: السيرفر يتأكد ويطلب من صاحب اللغم يفجّره (ويكمل بمسار 'gb' العادي)
  if(m.t==='gs'){
    if(!p.al)return;const o=R.pl.find(x=>x.id===m.id);if(!o||o===p||(R.teams&&o.t===p.t))return;
    const g=o.gl&&o.gl[m.gid|0];if(!g||g.done||g.k!=='mine'||now-g.t<GR.mine.arm)return;
    send(o,{t:'gs',gid:m.gid|0});return}
  if(m.t==='gb'){
    const g=p.gl&&p.gl[m.gid|0];if(!g||g.done)return;const G=GR[g.k];
    const el=now-g.t;if(el<(G.arm||G.fuse-500)||el>(G.life||G.fuse)+8000)return;
    const bx=+m.x,by=+m.y,bz=+m.z;if(![bx,by,bz].every(Number.isFinite)||by<-1||by>30)return;
    if(Math.hypot(bx-g.x,bz-g.z)>grReach(g,G)||by>g.ym+1.5)return;
    {const dd=Math.hypot(bx-g.x,bz-g.z);const mn=g.k==='mine';if(dd>(mn?3:8)&&g.vh>.5&&((bx-g.x)*g.vx+(bz-g.z)*g.vz)/(dd*g.vh)<(mn?.75:.5))return}   // الانفجار البعيد لازم يكون باتجاه الرمية (كان ينفع تفجّرها فوق أي عدو ضمن المدى)      // أبعد من اللي تقدر تقطعه بسرعتها/جاذبيتها = غش
    g.done=1;
    // الحارقة لصقت على لاعب: لازم يكون حي وقريب من مكان اللصق، وبعدها النار تتحرك معه
    const on=g.k==='incend'&&m.on?R.pl.find(x=>x.id===m.on&&x!==p&&x.im&&x.al&&Math.hypot(x.x-bx,x.z-bz)<=2.5&&by-(x.y||0)>-.5&&by-(x.y||0)<2.4):null;
    bm(R,{t:'gx',id:p.id,gid:m.gid|0,k:g.k,x:+bx.toFixed(2),y:+by.toFixed(2),z:+bz.toFixed(2),...(on?{on:on.id}:{})},p);
    if(G.fire){g.fire={x:bx,y:by,z:bz,end:now+G.dur,last:0,n:{}};if(on)Object.assign(g.fire,{on:on.id,d:on.d,oy:by-(on.y||0),fy:on.y||0});return}   // النار: الضرر يجي لاحقاً من رسائل gf (كل نص ثانية)
    const ids=Array.isArray(m.hits)?[...new Set(m.hits)].slice(0,8):[];
    for(const id of ids){
      const tg=R.pl.find(x=>x.id===id);if(!tg||!tg.im||!tg.al||tg.pr)continue;
      if(tg!==p&&R.teams&&tg.t===p.t)continue;
      const d=Math.hypot(tg.x-bx,tg.z-bz,bodyY(tg)-by);if(d>G.r+1.5)continue;
      if(g.k!=='smoke'&&wallBetween(mapData(R.map),[bx,by,bz],[tg.x,bodyY(tg),tg.z]))continue;   // جدار بين الانفجار والهدف
      if(g.k==='frag'){let dmg=0;for(const t of G.tiers)if(d<=t[0]){dmg=t[1];break}if(dmg>0)nade(R,p,tg,dmg,now,'x')}
      else if(g.k==='mine'){if(d<=G.r)nade(R,p,tg,G.dmg,now,'x')}
      else if(g.k==='conc')send(tg,{t:'cc',dur:+(G.dur*Math.max(.25,1-d/G.r)).toFixed(2)})
      else if(g.k==='flash')send(tg,{t:'fl',dur:+(G.dur*Math.max(.25,1-d/G.r)).toFixed(2),x:+bx.toFixed(2),y:+by.toFixed(2),z:+bz.toFixed(2)})}   // smoke: بدون ضرر. flash: العميل يقلّل المدة لو ما كان ناظر لها (يحتاج مكان الانفجار)
    return}
  // نار الحارقة / المولوتوف: الرامي يرسل كل ~0.5ث من يقف فيها، والسيرفر يتحقق من المكان والوقت ويطبّق dps/2 لكل نبضة (حد أقصى للنبضات لكل هدف)
  if(m.t==='gf'){
    const g=p.gl&&p.gl[m.gid|0],F=g&&g.fire;if(!F)return;const G=GR[g.k];
    if(now>F.end+700||now-F.last<400)return;F.last=now;
    if(F.on){const s=R.pl.find(x=>x.id===F.on);
      if(s&&s.im&&s.al&&s.d===F.d){F.x=s.x;F.z=s.z;F.fy=s.y||0;F.y=F.fy+F.oy}
      else{F.on=null;F.y=F.fy+.1}}                            // مات أو طلع: تطيح على الأرض مكانه الأخير
    const ids=Array.isArray(m.hits)?[...new Set(m.hits)].slice(0,8):[];
    for(const id of ids){
      const tg=R.pl.find(x=>x.id===id);if(!tg||!tg.im||!tg.al||tg.pr)continue;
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
    p.rk[rid]={t:now,x:m.x,y:m.y,z:m.z,dx:m.dx/dl,dz:m.dz/dl};
    bm(R,{t:'rk',id:p.id,rid,x:+m.x.toFixed(2),y:+m.y.toFixed(2),z:+m.z.toFixed(2),dx:+(m.dx/dl).toFixed(3),dy:+(m.dy/dl).toFixed(3),dz:+(m.dz/dl).toFixed(3)},p);return}
  // انفجار صاروخي: الرامي يرسل مكان الانفجار وقائمة من يطالهم (مع خط رؤية)، والسيرفر يعيد حساب المسافة من أماكنهم عنده ويتحقق إن الصاروخ ما قطع أكثر من سرعته بالوقت اللي مضى
  if(m.t==='cms'||m.t==='cmb'){cruiseMsg(R,p,m,now);return}
  if(m.t==='uavcall'){uavCall(R,p);return}
  if(m.t==='uavhit'){uavHit(R,p,now,m);return}
  if(m.t==='hcall'){heliCall(R,p,now,m);return}
  if(m.t==='rb'){
    const g=p.rk&&p.rk[m.rid|0];if(!g||g.done)return;
    const el=now-g.t;if(el<0||el>RK.life+1500)return;
    const bx=+m.x,by=+m.y,bz=+m.z;if(![bx,by,bz].every(Number.isFinite)||by<-3||by>30)return;
    if(Math.hypot(bx-g.x,bz-g.z)>RK.spd*(el/1000+.3)+3)return;
    {const hl=Math.hypot(g.dx,g.dz);if(hl>.2){const ux=g.dx/hl,uz=g.dz/hl,vx=bx-g.x,vz=bz-g.z,al=vx*ux+vz*uz,pp=Math.abs(vx*uz-vz*ux);if(al<-2||pp>3+.05*Math.max(0,al))return}   // الصاروخ يمشي بخط اتجاه الإطلاق (الجاذبية رأسية بس)
      if(wallBetween(mapData(R.map),[g.x,g.y,g.z],[bx,by,bz]))return}
    g.done=1;let kc=0;p.kw='rpg';
    bm(R,{t:'rx',id:p.id,rid:m.rid|0,x:+bx.toFixed(2),y:+by.toFixed(2),z:+bz.toFixed(2)},p);
    const ids=Array.isArray(m.hits)?[...new Set(m.hits)].slice(0,8):[];
    for(const id of ids){
      const tg=R.pl.find(x=>x.id===id);if(!tg||!tg.im||!tg.al||tg.pr)continue;
      if(tg!==p&&R.teams&&tg.t===p.t)continue;
      const d=Math.hypot(tg.x-bx,tg.z-bz,bodyY(tg)-by);if(d>RK.r+1.5)continue;
      if(wallBetween(mapData(R.map),[bx,by,bz],[tg.x,bodyY(tg),tg.z]))continue;
      let dmg=0;for(const t of RK.tiers)if(d<=t[0]){dmg=t[1];break}
      if(dmg>0&&nade(R,p,tg,dmg,now,'x'))kc=1}
    p.kw='';
    if(kc)ggKill(R,p);   // قتلة صاروخ تقدّم السلّم بطور لعبة الأسلحة (كان اللاعب يعلق عند درجة RPG)
    return}
  if(m.t==='hit'&&p.al){
    const tg=R.pl.find(x=>x.id===m.id);if(!tg||tg===p||!tg.al||!tg.im||tg.pr||tg.gone)return;
    if(R.teams&&tg.t===p.t)return;
    if(!wOK(p,m.w))return;   // سلاح مو بتجهيزك
    if(!has(WP,m.w))return;const W=WP[m.w];if(W.rocket)return;if(!W.pel){const cap=W.rpm>=300?3:1;p.hb=Math.min(cap,(p.hb??cap)+(now-(p.hbt||0))/(60000/W.rpm*.7));p.hbt=now;if(p.hb<1)return;p.hb--}   // الشوتقن: ما فيه فاصل بين دفعات خرطوش الطلقة الوحدة، الميزانية (p.sb) تضبطها
    // تعويض التأخير: نرجّع مكان الهدف للوقت اللي كان الرامي يشوفه (بنق + تأخير العرض)
    const lt=Math.max(0,Math.min(500,+m.lt||0)),T=now-lt,hs=tg.hist||[];let gx=tg.x,gz=tg.z;
    if(hs.length){if(T<=hs[0].t){gx=hs[0].x;gz=hs[0].z}else for(let i=hs.length-1;i>=0;i--){if(hs[i].t<=T){const a=hs[i],b=hs[i+1];if(b){const f=(T-a.t)/Math.max(1,b.t-a.t);gx=a.x+(b.x-a.x)*f;gz=a.z+(b.z-a.z)*f}else{gx=a.x;gz=a.z}break}}}
    // نرفض لو اللي ادّعاه العميل عن مكان الهدف بعيد عن مكانه الحقيقي وقتها
    if(!Number.isFinite(m.tx)||!Number.isFinite(m.tz)||Math.hypot(m.tx-gx,m.tz-gz)>HIT_TOL)return;   // tx/tz إلزامية (العميل يرسلها دائماً)
    const dist=Math.hypot(gx-p.x,gz-p.z);if(dist>150)return;
    if(W.melee&&dist>W.reach+1.5)return;                                             // الطعنة قريبة المدى: الهدف لازم يكون جنبك (مع سماح للتأخير)
    if(![m.hx,m.hy,m.hz,m.sx,m.sz].every(Number.isFinite))return;                 // لازم نقطة الإصابة ومكان الرامي
    if(Math.hypot(m.sx-p.x,m.sz-p.z)>2.5)return;                                       // مكان الرامي غير منطقي
    if(wallBetween(mapData(R.map),[m.sx,(p.y||0)+1.6,m.sz],[m.hx,m.hy,m.hz]))return;   // الرصاصة تخترق جدار
    const ty=tg.y||0;if(m.hy<ty-.4||m.hy>ty+2.4)return;                              // ارتفاعها ضمن جسمه
    let zn=Number.isInteger(m.part)&&m.part>=1&&m.part<=5?m.part:(m.head?2:1);if(m.head)zn=2;        // منطقة الإصابة
    // الوضعية وقت الطلقة: كل الوضعيات اللي مرّ فيها الهدف من (T-350) لين الحين (الانتقال عند العميل ياخذ ~0.3ث)، وتنقبل الإصابة لو تناسب وحدة منها
    const sts=new Set([tg.st|0]);for(const h of hs)if(h.t>=T-350)sts.add(h.st|0);
    const rel=m.hy-ty,hr=Math.hypot(m.hx-gx,m.hz-gz);let okz=0,okh=0;
    for(const si of sts){const S=STN[si];if(hr>S.far*HIT_FAR_K||rel>S.top)continue;                // نقطة الإصابة لازم تكون على جسمه بهالوضعية
      if(zn===2){if(rel>=S.hd&&hr>=S.hf){okh=1;okz=1}else if(rel>=S.body)okz=1}      // رأس بمكان غلط ينحسب صدر (لو مكانه مقبول كصدر)
      else if(zn===5?rel<=S.leg:(zn===1||zn===3)?rel>=S.body:1)okz=1}                 // الرجل ما تكون عند الصدر، والصدر/البطن ما يكونون عند القدم
    if(!okz)return;if(zn===2&&!okh)zn=1;
    // رأس دائم: بعد HS_MIN إصابة بسلاح آلي لو نسبة الرأس > HS_MAX تنحسب الإصابة صدر (يحد من الـ aimbot)
    if(W.auto&&!W.melee){if(p.ht0!==R.t0){p.ht0=R.t0;p.hn=0;p.hh=0}p.hn++;if(zn===2){if(p.hn>=HS_MIN&&p.hh/p.hn>HS_MAX){zn=1;p.sus=(p.sus|0)+1}else p.hh++}}
    let pn=1;if(W.pel){if(!(p.sb>0)||p.sbw!==m.w||now-(p.sbt||0)>3000)return;pn=Math.max(1,Math.min(p.sb,W.pel,m.n|0));p.sb-=pn}   // الشوتقن: كل طلقة لها ميزانية خرطوش (pel) تتوزع على دفعات الإصابة
    else{if((p.cr||0)<=0)return;p.cr--}                                                   // كل إصابة لازم لها طلقة (ذخيرة/تعبئة محسوبة)
    p.lh=now;const hd=zn===2?1:0,
      dmg=W.dmg*(W.pel?pn*(m.ns?1.2:1):1)*rangeK(W,dist)*zoneK(W,zn);   // الضرر = ضرر السلاح × (عدد الخرطوش اللي أصابت للشوتقن، m.n) × نقص المسافة × منطقة الجسم
    if(!Number.isFinite(dmg)||dmg<=0)return;
    hurtLog(tg,p,Math.min(dmg,hpNow(tg,now)),now);tg.hp=hpNow(tg,now)-dmg;tg.ld=now;tg.lb=p;spHp(R,tg,tg.hp);
    if(tg.hp<=0){tg.hp=0;tg.al=0;tg.sk=0;tg.skg=0;tg.hlg=0;tg.ug=0;p.k++;p.pts=(p.pts|0)+killPts(p);vulture(p,now);skKill(p);tg.d++;grClear(R,tg);
      send(tg,{t:'hp',hp:0});send(p,{t:'hm',head:hd,kill:1});const L=tg.dl&&tg.dl[p.id]||{};tg.dl=null;bm(R,{t:'die',id:tg.id,by:p.id,w:m.w,dm:Math.round(L.d||0),hn:L.n||0});ggKill(R,p);klCheck(R);
      reviveLater(R,tg,t0,p!==tg&&!tg.bot);}
    else{send(tg,{t:'hp',hp:Math.round(tg.hp)});send(p,{t:'hm',head:hd,kill:0})}}
}
setInterval(()=>wss.clients.forEach(ws=>{if(ws.P)flushS(ws.P)}),33);
// ===== بوتات الأونلاين: يضيفها الليدر من الغرفة، وحركتها وتصويبها كلها بالسيرفر =====
const BOT_LV=[null,{n:'سهل',react:900,hit:.16,gap:650,spd:2.1},{n:'متوسط',react:550,hit:.3,gap:400,spd:2.9},{n:'صعب',react:300,hit:.46,gap:260,spd:3.7}];
// تصويب بشري (نفس أرقام AIM_* في bots.gd): turn=سرعة اللف rad/s، lag=تأخر التصويب، err=خطأ أول نظرة، forgive/floor=أثر حركتك، settle/first=دقة أول طلقات، jump=ضد القفز
const BOT_WALK_TURN=10;   // rad/s: بدون هدف يلف جسمه بسرعة مع اتجاه مشيه (كان يمشي على جنب لحظة عند كل لفة)
const BOT_AIM=[null,{turn:2.4,lag:.40,err:1.2,forgive:1.5,floor:.2,settle:1.6,first:.3,jump:.35},{turn:3.8,lag:.25,err:.8,forgive:2.2,floor:.3,settle:1,first:.45,jump:.5},{turn:5.5,lag:.14,err:.45,forgive:3,floor:.45,settle:.6,first:.65,jump:.7}];
const wrapA=a=>Math.atan2(Math.sin(a),Math.cos(a));
function botAim(b,tg,dt){const H=BOT_AIM[b.bot];
  if(!tg){b.aimT=Math.max(0,(b.aimT||0)-dt*2);return}
  if(!(b.aimT>0)||b.aimId!==tg.id){const a=Math.random()*6.283;b.aimId=tg.id;b.aimT=0;b.aimx=tg.x+Math.cos(a)*H.err;b.aimz=tg.z+Math.sin(a)*H.err;b.aimy=tg.y||0}
  b.aimT+=dt;const k=1-Math.exp(-dt/H.lag);b.aimx+=(tg.x-b.aimx)*k;b.aimz+=(tg.z-b.aimz)*k;b.aimy+=((tg.y||0)-b.aimy)*k}
function botAimK(b,tg){const H=BOT_AIM[b.bot];
  return Math.max(H.floor,1-Math.hypot(tg.x-b.aimx,tg.z-b.aimz)/H.forgive)*(H.first+(1-H.first)*Math.min(1,b.aimT/H.settle))*(Math.abs((tg.y||0)-b.aimy)>.15?H.jump:1)}
const BOT_GUNS=['ak','ar','ak74','r1','r2','smg','mac10','ump','m249','snp','m200','mosin','benelli','remington','magnum','varyag','rpg','knife','spear'];
// المباراة الجماعية (من اللوبي، طورين: كل واحد لنفسه، أو 5 ضد 5): السيرفر وحده يحدد العدد والوقت والقتلات والبوتات
const OFF_N=7,OFF_HUMANS=5,OFF_TM=300,OFF_KL=20;   // كل واحد لنفسه
const OFF_TEAM=5,OFF_TTM=600,OFF_TKL=40;          // 5 ضد 5: البشر كلهم بفريق واحد (ويكمله بوتات) ضد 5 بوتات
// أسلحة البوتات: الرشاشات والرايفلات والشوزنات 90% (بالتساوي، 10% لكل واحد)، والنادرة كلها 10%
const BOT_RARE=['snp','m200','mosin','rpg','magnum','varyag','knife','spear'],BOT_MAIN=['ak','ar','ak74','r1','r2','smg','mac10','ump','m249','benelli','remington'];
const pick=a=>a[Math.random()*a.length|0];
const offGun=()=>{const r=Math.random();return pick(r<.10?BOT_RARE:BOT_MAIN)};
function offBots(R){R.pl=R.pl.filter(x=>!x.bot);const T=R.teams,N=T?OFF_TEAM*2:OFF_N;
  if(T)R.pl.forEach((x,i)=>{x.keep=[x.s,x.t];x.s=i;x.t=0});   // أماكن الغرفة ترجع بعد المباراة
  while(R.pl.length<N){const n=R.pl.length;addBot(R,2,T?n:null);if(R.pl.length===n)break;Object.assign(R.pl[n],{bg:'rnd',off:1})}}
function addBot(R,d,at=null){   // at = مكان محدد (مباراة 5 ضد 5 تتعدى MAXP)
  if(at==null&&R.pl.length>=MAXP)return;const L=BOT_LV[d];if(!L)return;
  let i=1;while(R.pl.some(x=>x.bot&&x.bi===i))i++;
  const s=at==null?pickSlot(R):at;
  R.pl.push({id:'b'+nid++,bot:d,bi:i,ws:{readyState:0,close(){}},n:`بوت ${i} (${L.n})`,s,t:at==null?(s<PER?0:1):(s<OFF_TEAM?0:1),R,rd:1,im:0,pm:0,pk:{b:'',g:'',r:''},x:0,y:0,z:0,st:0,hp:100,ld:0,al:1,k:0,d:0,a:0});
  lobby(R)}
// حدود الماب من نقاط الظهور: البوت ما يطلع برا
const inMap=(md,x,z)=>{const q=md.bb||(md.bb=[0,1].flatMap(i=>{const v=md.sp.map(p=>p[i]);return[Math.min(...v)-2,Math.max(...v)+2]}));return x>=q[0]&&x<=q[1]&&z>=q[2]&&z<=q[3]};
// حدود الساحة لكل خريطة (نفس حدود اللاعب): البوت ما يطلع برا الأسوار مهما كان سبب الحركة (مشي أو تسلق)
const BOUNDS={ship:[-19.5,19.5,-19.5,19.5],train:[-29.5,29.5,-14.5,74.5]};
const keepIn=(md,b)=>{const q=md&&BOUNDS[md.n];if(q){b.x=Math.max(q[0],Math.min(q[1],b.x));b.z=Math.max(q[2],Math.min(q[3],b.z))}};
const botClear=(md,x,z,nx,nz)=>inMap(md,nx,nz)&&![-.35,0,.35].some(o=>wallBetween(md,[x+o,.5,z],[nx+o,.5,nz])||wallBetween(md,[x,.5,z+o],[nx,.5,nz+o]));
const BOT_AI=[null,{fov:1.2,flee:25,crowd:9,fight:0},{fov:1.5,flee:30,crowd:3,fight:1},{fov:1.9,flee:40,crowd:3,fight:1}];
const angTo=(b,o)=>{const a=Math.atan2(-(o.x-b.x),o.z-b.z)-(b.yw||0);return Math.abs(Math.atan2(Math.sin(a),Math.cos(a)))};
// 0 ما يشوفه | 1 يشوف جسمه | 2 يشوف رأسه بس (ورا ساتر)
const sees=(md,b,o)=>{const e=[b.x,(b.y||0)+(b.st?1:1.5),b.z],y=o.y||0,s=o.st|0,at=h=>!wallBetween(md,e,[o.x,y+h,o.z]);
  return at([1,.65,.3][s])||at([1.29,.91,.45][s])?1:at([1.75,1.37,.55][s])?2:0};
// تحليل الماب: شبكة 0.5م للمشي حول الصناديق + تقييم الكفر والتسلق
const solidAt=(md,x,z)=>md.b.some(B=>{if(B[1]-B[4]>1.5||B[1]+B[4]<.35)return false;const c=Math.cos(B[6]),s=Math.sin(B[6]),dx=x-B[0],dz=z-B[2];return Math.abs(dx*c-dz*s)<B[3]+.4&&Math.abs(dx*s+dz*c)<B[5]+.4});
function grid(md){if(md.g)return md.g;inMap(md,0,0);const[x0,x1,z0,z1]=md.bb,w=Math.ceil((x1-x0)*2),h=Math.ceil((z1-z0)*2),f=new Uint8Array(w*h);
  for(let j=0;j<h;j++)for(let i=0;i<w;i++)f[j*w+i]=solidAt(md,x0+i/2+.25,z0+j/2+.25)?0:1;return md.g={x0,z0,w,h,f}}
// النقطة التالية في الطريق للهدف (يلف حول الحاويات)
function route(md,b,t,now){
  if(botClear(md,b.x,b.z,t[0],t[1]))return t;
  if(b.wp&&now<b.wpT&&Math.hypot(b.wp[0]-b.x,b.wp[1]-b.z)>.3)return b.wp;
  const G=grid(md),{x0,z0,w,h,f}=G,id=(x,z)=>Math.max(0,Math.min(h-1,(z-z0)*2|0))*w+Math.max(0,Math.min(w-1,(x-x0)*2|0));
  const s=id(b.x,b.z),g=id(t[0],t[1]),pr=new Int32Array(w*h).fill(-1),q=[g];pr[g]=g;
  for(let k=0;k<q.length&&pr[s]<0;k++){const c=q[k],ci=c%w,cj=c/w|0;
    for(const[di,dj]of[[1,0],[-1,0],[0,1],[0,-1],[1,1],[1,-1],[-1,1],[-1,-1]]){const i=ci+di,j=cj+dj,n=j*w+i;
      if(i<0||j<0||i>=w||j>=h||pr[n]>=0||!(f[n]||n===s)||di&&dj&&(!f[cj*w+i]||!f[j*w+ci]))continue;pr[n]=c;q.push(n)}}
  if(pr[s]<0)return null;
  let c=s,wp=null;for(let k=0;k<12&&c!==g;k++){c=pr[c];const p=[x0+(c%w)/2+.25,z0+(c/w|0)/2+.25];if(!wp||botClear(md,b.x,b.z,p[0],p[1]))wp=p;else break}
  b.wp=wp;b.wpT=now+500;return wp}
const hid=(md,t,x,y,z)=>wallBetween(md,[t.x,(t.y||0)+1.5,t.z],[x,y,z]);
// كفر كويس: يغطي الرأس (أو الجسم وهو جالس)، قريب، له جنب يطل منه، وما عليه بوت ثاني
function findCover(md,b,threats,mates){
  const c=[];
  for(const B of md.b){if(B[1]+B[4]<.9||B[1]-B[4]>.5||Math.hypot(B[0]-b.x,B[2]-b.z)>16)continue;
    const co=Math.cos(B[6]),s=Math.sin(B[6]);
    for(const[lx,lz]of[[B[3]+.6,0],[-B[3]-.6,0],[0,B[5]+.6],[0,-B[5]-.6]]){const x=B[0]+lx*co+lz*s,z=B[2]-lx*s+lz*co;
      if(!inMap(md,x,z)||solidAt(md,x,z))continue;
      let sc=Math.hypot(x-b.x,z-b.z);for(const t of threats)sc+=Math.max(0,8-Math.hypot(t.x-x,t.z-z))*4;
      if(mates.some(m=>Math.hypot(m.x-x,m.z-z)<2.5))sc+=6;
      c.push({x,z,sc,edge:Math.max(B[3],B[5])+.6})}}
  let best=null;
  const main=threats[0];if(!main)return null;   // لازم الساتر يكون بينه وبين اللي يطلق عليه
  for(const p of c.filter(p=>{const d=Math.hypot(main.x-p.x,main.z-p.z)||1,sx=-(main.z-p.z)/d*.35,sz=(main.x-p.x)/d*.35;return[-1,0,1].every(k=>hid(md,main,p.x+sx*k,1,p.z+sz*k))&&hid(md,main,p.x,.65,p.z)}).sort((a,d)=>a.sc-d.sc).slice(0,14)){
    let sc=p.sc,low=0;
    for(const t of threats){if(!hid(md,t,p.x,1,p.z))sc+=100;else if(!hid(md,t,p.x,1.6,p.z))low=1}
    const t=threats[0],d=Math.hypot(t.x-p.x,t.z-p.z)||1,ux=-(t.z-p.z)/d,uz=(t.x-p.x)/d;
    const E=p.edge,k=[1.1,-1.1,2,-2,E,-E,E+.9,-E-.9].find(k=>botClear(md,p.x,p.z,p.x+ux*k,p.z+uz*k)&&!hid(md,t,p.x+ux*k,1.5,p.z+uz*k));
    sc+=(k===undefined?6:0)+(low?3:0);
    if(!best||sc<best.sc)best={x:p.x,z:p.z,sc,low,peek:k===undefined?null:[p.x+ux*k,p.z+uz*k]}}
  return best}
// يتسلق بس لو من فوق يشوف مكان الخصم ومن تحت ما يشوفه
function findClimb(md,b,t){
  if(!hid(md,t,b.x,1.5,b.z))return null;
  for(const B of md.b){const top=B[1]+B[4],d=Math.hypot(B[0]-b.x,B[2]-b.z);
    if(top<.9||top>1.7||B[1]-B[4]>.3||d>6||d<.1||hid(md,t,B[0],top+1.5,B[2]))continue;
    if(wallBetween(md,[B[0],top+.2,B[2]],[B[0],top+1.8,B[2]]))continue;
    const r=Math.max(B[3],B[5])+.6,x=B[0]+(b.x-B[0])/d*r,z=B[2]+(b.z-B[2])/d*r;
    if(!solidAt(md,x,z))return{x,z,bx:B[0],bz:B[2],top,t0:0}}
  return null}
const climbDown=b=>{if(b.cl&&b.cl.t0){b.x=b.cl.x;b.z=b.cl.z}b.cl=null;b.y=0};
// المكان المتوقع يطلع منه الخصم: أول نقطة على طريقه (من آخر مكان معروف) تنشاف من مكان الكمين
function cornerOf(md,from,spot){const w={x:from.x,z:from.z};
  for(let i=0;i<10;i++){if(!wallBetween(md,[spot[0],1.5,spot[1]],[w.x,1.5,w.z]))break;const n=route(md,w,spot,0);if(!n)break;
    const d=Math.hypot(n[0]-w.x,n[1]-w.z);if(d<.1)break;const k=Math.min(1,.8/d);w.x+=(n[0]-w.x)*k;w.z+=(n[1]-w.z)*k;w.wp=null}
  return[w.x,w.z]}
// بعد ما ينضرب: يهجم أو ينسحب ويكمن، حسب دمه ودم خصمه (لو يشوفه) وطلقاته وأصحابه ومستواه
function decide(R,b,md,now,hp,w){
  const o=b.lb,m=b.mem.get(o.id),d=Math.hypot(o.x-b.x,o.z-b.z);
  let s=hp/100+[0,-.15,0,.15][b.bot];if(m&&m.vis&&hpNow(o,now)<50)s+=.3;if(m&&m.vis&&d<8)s+=.2;if(b.am<WM[w].mag*.3)s-=.4;
  s+=.15*R.pl.filter(q=>q!==b&&q.al&&R.teams&&q.t===b.t&&Math.hypot(q.x-b.x,q.z-b.z)<10).length;
  const G=WP[w];if(G.pel)s+=.25;if(!G.pel&&!G.rocket&&!G.melee&&G.rpm<=60)s-=.3;
  s+={sg:.25,smg:.25,rpg:-.3,lmg:-.1}[botStyle(w,G)]||0;
  b.decT=now+3000;
  if(s>.95||b.bot===3&&hp>=50&&!b.rlEnd&&!['sn','rpg'].includes(botStyle(w,G))){b.push=now+3000;b.amb=null;return}
  // ما يعرف مكانك بالضبط لو ما شافك: يقدّره تقريباً
  const t=m?{x:m.x,z:m.z}:{x:o.x+Math.random()*12-6,z:o.z+Math.random()*12-6};
  const C=findCover(md,b,[t],R.pl.filter(q=>q.bot&&q!==b&&q.al));
  if(C)b.amb={C,look:cornerOf(md,t,[C.x,C.z]),until:now+9000}}
// صاروخ البوت: نفس سرعة وانفجار صاروخ اللاعب، وتقدر تهرب منه
function botRocket(R,b,tg,md,L,now){
  const o=[b.x,(b.y||0)+1.35,b.z],miss=(1-L.hit)*2,a=[b.aimx+(Math.random()*2-1)*miss,b.aimy+.3,b.aimz+(Math.random()*2-1)*miss];
  const v=[a[0]-o[0],a[1]-o[1],a[2]-o[2]],len=Math.hypot(...v)||1,dir=v.map(q=>q/len);
  let at=a;for(let s=1;s<len;s+=.5){const q=o.map((c,i)=>c+dir[i]*s);if(wallBetween(md,o,q)){at=o.map((c,i)=>c+dir[i]*(s-.5));break}}
  const d=Math.hypot(at[0]-o[0],at[1]-o[1],at[2]-o[2]),t=d<32?(-22+Math.sqrt(484+90*d))/45:.8+(d-32)/58;
  const rid=b.rid=(b.rid||0)+1,t0=R.t0,r=q=>+q.toFixed(3);
  bm(R,{t:'rk',id:b.id,rid,x:r(o[0]),y:r(o[1]),z:r(o[2]),dx:r(dir[0]),dy:r(dir[1]),dz:r(dir[2])});
  setTimeout(()=>{if(!R.on||R.t0!==t0)return;const nw=Date.now();bm(R,{t:'rx',id:b.id,rid,x:r(at[0]),y:r(at[1]),z:r(at[2])});
    b.bw='rpg';let kc=0;
    for(const p of R.pl){if(p===b||!p.im||!p.al||p.pr||(R.teams&&p.t===b.t))continue;
      const h=Math.hypot(p.x-at[0],p.z-at[2],bodyY(p)-at[1]);let dmg=0;for(const k of RK.tiers)if(h<=k[0]){dmg=k[1];break}
      if(dmg&&!wallBetween(md,at,[p.x,bodyY(p),p.z])&&nade(R,b,p,dmg*(p.bot?1:BOT_DMG),nw,'x'))kc=1}
    if(kc)ggKill(R,b)},t*1000)}
const BOT_RC={ak:[6.8,2.8],ar:[4.2,1.4],smg:[2.8,2.2],mac10:[3.4,3.0],ump:[3.2,1.8],snp:[20.0,0.0],r1:[3.8,2.4],r2:[7.4,3.1],ak74:[5.0,2.0],m200:[24.0,0.0],mosin:[14.0,0.0],m249:[3.4,1.9],benelli:[10.0,1.5],remington:[15.0,2.0],magnum:[14.0,1.2],varyag:[5.2,1.0],rpg:[46.0,3.0]};   // [up, sd] من FEEL في weapons.gd
// ارتداد البوت مثل اللاعب، ويسحب السلاح ضده بعد أول طلقتين (الأصعب يتحكم أحسن). يرجع معامل الدقة حسب البعد
function botRecoil(b,w,d,t){const g=BOT_RC[w];if(!g)return 1;
  const k=Math.exp(-Math.max(0,t-(b.rcT||0)-120)*.009);let p=(b.rcP||0)*k,y=(b.rcY||0)*k,n=k<.5?0:b.rcN||0;
  const r=.35/Math.max(d,3),acc=r/(r+.6*Math.hypot(p,y));
  const up=g[0]/1000*(1+Math.min(n,10)*.05),sd=Math.sin(n*.45+1)*(.6+Math.min(n,12)*.08)*1.6*g[1]/1000,c=n<2?0:[0,.35,.6,.8][b.bot]*(.7+Math.random()*.6);
  b.rcP=p+up*(1-c);b.rcY=y+sd*(1-c*.7);b.rcN=n+1;b.rcT=t;return acc}
const BOT_FEEL={ak:[0.95,0.30],ar:[1.0,0.24],smg:[1.08,0.16],mac10:[1.10,0.13],ump:[1.06,0.19],snp:[0.86,0.44],r1:[1.05,0.20],r2:[0.92,0.34],ak74:[0.97,0.27],m200:[0.80,0.56],mosin:[0.90,0.40],m249:[0.82,0.46],benelli:[0.95,0.28],remington:[0.9,0.36],magnum:[1.04,0.18],varyag:[1.06,0.14],rpg:[0.78,0.34],knife:[1.12,0.2],spear:[1.04,0.2]};   // [mv, ads] من FEEL في weapons.gd
const BOT_DMG=1;
const botStyle=(w,W)=>W.melee?'':W.rocket?'rpg':W.pel?'sg':W.rpm<=60?'sn':w==='smg'||w==='mac10'||w==='ump'?'smg':w==='m249'?'lmg':'';   // same as BOT_DMG_MUL in bots.gd
// فردي ولعبة الأسلحة: رسبونات الحاويات
const spMd=(R,md)=>md&&!R.teams&&md.ffa.length?{...md,sp:md.ffa}:md;
const spMid=md=>{const z=md.sp.map(q=>q[1]);return(Math.min(...z)+Math.max(...z))/2};
// نفس _go_spawn في online_round.gd: كل لاعب وبوت له نقطة محسوبة من ترتيب ord، فما يتكررون
function goSpawn(R,md,p){const idx=(R.ord||[]).indexOf(p.id);if(idx<0)return null;const P=md.sp,d=(a,c)=>Math.hypot(a[0]-c[0],a[1]-c[1]);
  if(!R.teams){const ch=[P[0]];while(ch.length<=idx){let best=P[0],bd=-1;for(const q of P){const m=Math.min(...ch.map(c=>d(q,c)));if(m>bd){bd=m;best=q}}ch.push(best)}return ch[idx]}
  const mid=spMid(md),mine=P.filter(q=>(q[1]>mid)===(p.t===0)),other=P.filter(q=>(q[1]>mid)!==(p.t===0));if(!mine.length)return null;
  const oc=other.length?[other.reduce((s,q)=>s+q[0],0)/other.length,other.reduce((s,q)=>s+q[1],0)/other.length]:[0,0];
  let an=mine[0];if(other.length)for(const q of mine)if(d(q,oc)>d(an,oc))an=q;
  const srt=[...mine].sort((a,c)=>d(a,an)-d(c,an)),team=new Map(R.pl.map(x=>[x.id,x.t]));
  const k=R.ord.slice(0,idx).filter(id=>team.get(id)===p.t).length;return srt[k%srt.length]}
// رسبون البوت أثناء الجولة: نفس قاعدة spawn_picker.gd (مخفي وبعيد، ما يتكرر آخر مكان، والمنطقة الأخيرة فرصتها أقل 30%)
function botSpawn(R,md,b){const others=R.pl.filter(o=>o!==b&&o.im&&o.al),foes=others.filter(o=>!(R.teams&&o.t===b.t));
  const near=(q,l)=>Math.min(999,...l.map(o=>Math.hypot(o.x-q[0],o.z-q[1])));
  const seen=q=>foes.some(o=>Math.hypot(o.x-q[0],o.z-q[1])<=75&&[1.6,1].some(h=>!wallBetween(md,[o.x,(o.y||0)+1.6,o.z],[q[0],h,q[1]])));
  const all=md.sp.filter(q=>near(q,others)>=4).map(q=>({q,d:near(q,foes),hid:!seen(q),k:q[0]+','+q[1]}));
  if(!all.length)return[...md.sp].sort((a,c)=>near(c,others)-near(a,others))[0];
  const rec=b.spR||(b.spR=[]);let pool=[];
  for(const[skip,min,hid]of[[3,12,1],[1,12,1],[1,20,0],[1,8,1],[1,0,0]]){const s=rec.slice(-skip);pool=all.filter(c=>!s.includes(c.k)&&c.d>=min&&(c.hid||!hid));if(pool.length)break}
  if(!pool.length)pool=all;
  pool.sort((a,c)=>c.d-a.d);const best=Math.max(pool[0].d,.1),n=Math.max(pool.filter(c=>c.d>=best*.6).length,Math.min(4,pool.length)),L=b.spL;
  const top=pool.slice(0,n),w=top.map(c=>(c.d/best)**2*(L&&Math.hypot(c.q[0]-L[0],c.q[1]-L[1])<8?.7:1));
  let r=Math.random()*w.reduce((a,c)=>a+c,0),i=0;while(i<n-1&&(r-=w[i])>0)i++;
  const c=top[i];rec.push(c.k);if(rec.length>3)rec.shift();b.spL=c.q;return c.q}
function botTick(R,b,md,now){
  const L=BOT_LV[b.bot],A=BOT_AI[b.bot],foes=R.pl.filter(o=>o!==b&&o.im&&o.al&&!o.pr&&!o.gone&&!(R.teams&&o.t===b.t));
  if(b.rt!==R.t0||b.free){   // بداية الجولة أو رجع بعد الموت: أبعد نقطة ظهور عن الخصوم، وينسى كل شي
    const sm=spMd(R,md),bm={...sm,sp:sm.sp.filter(a=>!(a[2]>0))};   // البوت ما يظهر فوق
    let q=b.rt!==R.t0&&goSpawn(R,sm,b);if(!q||q[2]>0)q=botSpawn(R,bm,b);
    b.rt=R.t0;b.free=0;b.side=false;b.rw=b.off?offGun():b.bg==='rnd'?BOT_GUNS[Math.random()*BOT_GUNS.length|0]:b.bg||'ak';b.x=q[0];b.z=q[1];b.y=0;b.st=0;b.yw=0;b.hist=[];b.goal=null;b.cover=null;b.coverT=0;b.cl=null;b.clT=0;b.wp=null;b.amb=null;b.push=0;b.decT=0;b.seenLd=b.ld;b.mem=new Map();b.tid=null;b.w=null;b.lb=null;b.rlEnd=0;b.aimT=0}
  const y0=b.yw||0,dt=Math.min(.2,(now-(b.ls||now-66))/1000);
  if(R.ph===3&&b.al){
    let w=R.gg?GG[Math.min(b.lv|0,GG.length-1)]:b.rw||'ak',W=WP[w],hp=hpNow(b,now);
    // بوت الآر بي جي: خصم قريب يشوفه = يسحب مسدس، ولما يبعد يرجع للقاذف
    if(w==='rpg'&&!R.gg){const near=R.pl.some(q=>q!==b&&q.al&&q.im&&!q.gone&&!(R.teams&&q.t===b.t)&&Math.hypot(q.x-b.x,q.z-b.z)<(b.side?11:8)&&!wallBetween(md,[b.x,1.5,b.z],[q.x,bodyY(q),q.z]));
      if(near!==!!b.side){b.side=near;const am=b.am,rl=b.rlEnd;b.am=near?WM.varyag.mag:b.am2;b.rlEnd=near?0:b.rl2;if(near){b.am2=am;b.rl2=rl}b.sht=now+500-60000/WP[near?'varyag':'rpg'].rpm}
      if(near){w='varyag';W=WP[w]}}
    if(b.cwW!==w||now>(b.cwT||0)){b.cwW=w;b.cwT=now+3000;bm(R,{t:'cw',id:b.id,w},b)}   // عشان يطلع سلاح البوت بيده عند اللاعبين
    if(b.w!==w){b.w=w;b.am=WM[w].mag;b.rlEnd=0}
    if(b.rlEnd&&now>=b.rlEnd){b.am=WM[w].mag;b.rlEnd=0}
    // الإدراك: يشوف اللي قدامه، ويحس باللي قريب أو يطلق أو ضربه، ويتذكر آخر مكان 4 ثواني
    for(const o of foes){const d=Math.hypot(o.x-b.x,o.z-b.z),hit=b.lb===o&&now-b.ld<3000,loud=now-(o.sht||0)<1200;
      let m=b.mem.get(o.id);const known=m&&now-m.t<1500;
      const v=(angTo(b,o)<A.fov||d<4||hit||loud||known)?sees(md,b,o):0;
      if(v){
        if(!m||now-m.t>600)b.mem.set(o.id,m={since:now});
        Object.assign(m,{o,x:o.x,z:o.z,t:now,d,vis:1,head:v===2,hit,loud})}
      else if(m)m.vis=0}
    for(const[id,m]of b.mem)if(now-m.t>4000||!m.o.al||!foes.includes(m.o))b.mem.delete(id);
    if(R.teams)for(const q of R.pl){   // نداء الفريق: زميل شاف خصم، أو انقتل، فيعرف القريبين المكان التقريبي
      if(q===b||!q.bot||q.t!==b.t||Math.hypot(q.x-b.x,q.z-b.z)>35)continue;
      const tell=(o,x,z,e)=>{if(o&&foes.includes(o)&&!b.mem.has(o.id))b.mem.set(o.id,{o,x:x+(Math.random()*2-1)*e,z:z+(Math.random()*2-1)*e,t:now,since:now,d:Math.hypot(x-b.x,z-b.z),vis:0})};
      if(!q.al){if(now-q.ld<1500&&q.lb)tell(q.lb,q.lb.x,q.lb.z,7)}
      else if(q.mem)for(const m of q.mem.values())if(m.vis)tell(m.o,m.x,m.z,4)}
    const known=[...b.mem.values()],vis=known.filter(m=>m.vis);
    // اختيار الهدف: الأقرب، ثم اللي يضربني، ثم الأضعف. ما يغيّر هدفه إلا لو فيه أولى منه بوضوح
    const score=m=>m.d-(m.hit?14:0)-(m.loud?3:0)-(100-hpNow(m.o,now))*.1-(m.o.id===b.tid?6:0);
    const tm=vis.sort((a,c)=>score(a)-score(c))[0],tg=tm&&tm.o,td=tm&&tm.d;
    if(tg&&tg.id!==b.tid){b.tid=tg.id;b.lock=now}
    // التخبي: دم قليل، أو يعبّي، أو أكثر من خصم عليه
    if(!b.hiding&&(b.rlEnd||hp<A.flee||(vis.length>=A.crowd&&hp<85)))b.hiding=1;
    else if(b.hiding&&!b.rlEnd&&hp>=Math.min(90,A.flee+30)&&vis.length<A.crowd){b.hiding=0;b.cover=null;b.coverT=0}
    if(b.ld&&b.ld!==b.seenLd&&b.lb&&now-b.ld<500){b.seenLd=b.ld;if(now>(b.decT||0)&&!W.melee){climbDown(b);decide(R,b,md,now,hp,w)}}
    if(b.amb&&now>b.amb.until)b.amb=null;
    if(now<(b.push||0)||now<(b.calm||0)&&!vis.length)b.hiding=0;
    if(b.amb&&tg)b.amb.look=[tg.x,tg.z];
    // يراقب خصم واحد ثابت (اللي ضربه، ثم آخر هدف) عشان ما ينط بنظره بين الخصوم
    const watch=(now-(b.ld||0)<3000&&b.lb&&b.mem.get(b.lb.id))||b.mem.get(b.tid)||known[0];
    let goal=null,speed=L.spd*(BOT_FEEL[w]||[1])[0];
    if(b.amb){const{C,look}=b.amb;climbDown(b);b.peeking=false;
      if(Math.hypot(C.x-b.x,C.z-b.z)>.3){goal=[C.x,C.z];b.st=0}
      else if(tm&&!hid(md,tm,b.x,.65,b.z)){b.amb=null;b.st=0}
      else{b.st=C.low&&(b.rlEnd||!vis.length&&now%3000<1400)?1:0;if(!vis.length)b.yw=Math.atan2(-(look[0]-b.x),look[1]-b.z)}}
    else if(b.hiding&&known.length){
      climbDown(b);
      const shooter=(b.lb&&b.mem.get(b.lb.id))||tm||known[0];
      // انكشف وهو ورا الساتر (الخصم لف عليه): يدور ساتر غيره
      if(b.cover&&!b.peeking&&now>(b.reT||0)&&Math.hypot(b.cover.x-b.x,b.cover.z-b.z)<=.3&&!hid(md,shooter,b.x,.65,b.z)){b.coverT=0;b.reT=now+800}
      if(now>b.coverT){known.sort((a,c)=>(c===shooter)-(a===shooter));b.cover=findCover(md,b,known,R.pl.filter(o=>o.bot&&o!==b&&o.al));b.coverT=now+3600;b.cyc=now}
      const C=b.cover;
      if(C){const peek=b.peeking=!!(C.peek&&!b.rlEnd&&hp>=A.flee&&(now-b.cyc)%3600>2700),to=peek?C.peek:[C.x,C.z];
        if(Math.hypot(to[0]-b.x,to[1]-b.z)>.3){goal=to;b.st=0}else b.st=!peek&&C.low&&hid(md,shooter,b.x,.65,b.z)?1:0}
      else{b.hiding=0;b.st=0}}   // ما فيه ساتر: يواجهك بدل ما يجلس مكشوف
    else{b.st=0;b.cover=null;b.peeking=false;
      const last0=known[0];
      if(!b.cl&&A.fight&&!vis.length&&last0&&hp>60&&now>(b.clT||0)){b.clT=now+2000;b.cl=findClimb(md,b,last0);if(b.cl)b.cl.born=now}
      if(b.cl&&(W.melee||!b.cl.t0&&now-b.cl.born>4000||b.cl.t0&&b.lb&&now-b.ld<300))climbDown(b);
      if(b.cl){const K=b.cl;
        if(!K.t0){if(Math.hypot(K.x-b.x,K.z-b.z)>.4)goal=[K.x,K.z];else K.t0=now}
        else{const e=now-K.t0,up=Math.max(0,Math.min(1,e/600,(5000-e)/500));b.x=K.x+(K.bx-K.x)*up;b.z=K.z+(K.bz-K.z)*up;b.y=K.top*Math.min(1,up*1.6);
          if(e>=5000){climbDown(b);b.clT=now+10000}}}
      else
      if(tg&&!W.melee&&td<(W.rpm<=60&&!W.pel&&!W.rocket?60:W.pel?22:24)&&!(now<b.push&&td>5)){   // اشتباك: يتحرك يمين ويسار (متوسط وصعب)
        const sniper=!W.pel&&!W.rocket&&W.rpm<=60;
        if(sniper&&td<9&&A.fight){goal=[b.x+(b.x-tg.x)/(td||1)*3,b.z+(b.z-tg.z)/(td||1)*3];if(!botClear(md,b.x,b.z,goal[0],goal[1]))goal=null}
        else if(sniper){}   // القناص من بعيد يثبت ويصوّب
else if(W.pel&&td>4&&A.fight){const k=(Math.sin(now/600+b.x)>0?2.5:-2.5)/td;goal=[tg.x-(tg.z-b.z)*k,tg.z+(tg.x-b.x)*k];if(!botClear(md,b.x,b.z,goal[0],goal[1]))goal=[tg.x,tg.z]}   // الشوزن يقرب متعرج
        else if(A.fight){if(!b.goal||now>b.goalT){const k=(Math.random()<.5?-2:2)/(td||1);b.goal=[b.x-(tg.z-b.z)*k,b.z+(tg.x-b.x)*k];b.goalT=now+800}
          goal=b.goal;speed*=.7}}
      else{
        if(!b.goal||now>b.goalT){   // يطارد آخر مكان شاف فيه خصم، وإلا يتمشى نحو أقرب واحد
          const last=known.sort((a,c)=>a.d-c.d)[0]||foes.map(o=>({x:o.x,z:o.z,d:Math.hypot(o.x-b.x,o.z-b.z)})).sort((a,c)=>a.d-c.d)[0];
          let g=last&&!solidAt(md,last.x,last.z)&&Math.hypot(last.x-b.x,last.z-b.z)>1?[last.x,last.z]:null;
          for(let k=0;!g&&k<8;k++){const a=Math.random()*6.283,r=2+Math.random()*9,x=b.x+Math.cos(a)*r,z=b.z+Math.sin(a)*r;if(botClear(md,b.x,b.z,x,z))g=[x,z]}
          b.goal=g;b.goalT=now+2000}
        goal=b.goal}}
    const cls=botStyle(w,W),le=watch;   // أسلوب اللعب حسب السلاح
    if(cls&&!vis.length&&le&&!b.cl&&!b.amb){
      if(cls==='sg'||cls==='smg'){b.hiding=0;goal=[le.x,le.z]}   // يهجم على مكانك
      else{if(!b.post||now>b.postT){const[lo,hi]={sn:[14,30],lmg:[8,20],rpg:[10,22]}[cls],far=q=>Math.hypot(q[0]-b.x,q[1]-b.z);
          b.post=md.sp.filter(q=>{const d=Math.hypot(q[0]-le.x,q[1]-le.z);return d>=lo&&d<=hi&&botClear(md,q[0],q[1],le.x,le.z)}).sort((p,q)=>far(p)-far(q))[0]||[b.x,b.z];b.postT=now+6000+Math.random()*4000}
        b.hiding=0;if(Math.hypot(b.post[0]-b.x,b.post[1]-b.z)>1)goal=b.post;else{goal=null;b.yw=Math.atan2(-(le.x-b.x),le.z-b.z)}}}   // يثبت ويراقب
    if((cls==='sg'||cls==='smg')&&tg&&!b.cl&&hp>30&&td>(cls==='sg'?4:9)){b.hiding=0;b.amb=null;const k=(Math.sin(now/600+b.x)>0?1.5:-1.5)/td;   // يقرب متعرج ولا يتخبى
      const g=[tg.x-(tg.z-b.z)*k,tg.z+(tg.x-b.x)*k];goal=botClear(md,b.x,b.z,g[0],g[1])?g:[tg.x,tg.z]}
    if(cls==='rpg'&&tg&&(b.rlEnd||R.gg&&td<9)){const g=[b.x+(b.x-tg.x)/(td||1)*3,b.z+(b.z-tg.z)/(td||1)*3];if(botClear(md,b.x,b.z,g[0],g[1]))goal=g}
    if(W.melee){   // السكين والرمح: إذا رميت عليه وهو جاي، يروح لساتر قريب ثم يرجع
      if(tg&&td>3.5&&(now-(b.ld||0)<600||now-(tg.sht||0)<400)&&!(b.dodge&&now<b.dodge.t)){
        const far=q=>Math.hypot(q[0]-tg.x,q[1]-tg.z),hid=md.sp.filter(q=>Math.hypot(q[0]-b.x,q[1]-b.z)<12&&!botClear(md,q[0],q[1],tg.x,tg.z)).sort((p,q)=>far(p)-far(q))[0];
        const s=Math.random()<.5?-4:4,side=[b.x-(tg.z-b.z)/td*s,b.z+(tg.x-b.x)/td*s];
        b.dodge={p:hid||(botClear(md,b.x,b.z,side[0],side[1])?side:null),t:now+1500}}
      if(b.dodge&&now<b.dodge.t&&b.dodge.p&&!(tg&&td<=3.5))goal=b.dodge.p}
    const lk=!vis.length&&(!cls||cls==='smg'||cls==='sg')&&!b.hiding&&!b.amb&&!b.cl&&watch,sneak=lk&&!W.melee&&Math.hypot(lk.x-b.x,lk.z-b.z)<12;if(sneak)speed*=.6;
    if(goal){goal=route(md,b,goal,now);if(!goal){b.goal=null;b.cover=null}}
    if(goal){const dx=goal[0]-b.x,dz=goal[1]-b.z,d=Math.hypot(dx,dz),n=Math.min(d,speed*.066),x=b.x+dx/(d||1)*n,z=b.z+dz/(d||1)*n;
      if(!botClear(md,b.x,b.z,x,z)){b.goal=null;b.cover=null;b.wp=null}else{b.x=x;b.z=z;b.yw=Math.atan2(-dx,dz);if(d<.4)b.goal=null}}
    keepIn(md,b);
botAim(b,tg,dt);
    const face=tg?{x:b.aimx,z:b.aimz}:(!b.amb&&b.hiding&&watch)||(sneak&&lk);if(face)b.yw=Math.atan2(-(face.x-b.x),face.z-b.z);
    if(W.melee){b.hiding=0;b.amb=null}
    {const d=wrapA(b.yw-y0),m=Math.min(face?BOT_AIM[b.bot].turn:Math.max(BOT_AIM[b.bot].turn,BOT_WALK_TURN),Math.abs(d)*8+.4)*dt;b.yw=y0+Math.max(-m,Math.min(m,d))}
    const aimed=W.melee||!!tg&&Math.abs(wrapA(Math.atan2(-(b.aimx-b.x),b.aimz-b.z)-b.yw))<.3;
    const rel=()=>{if(!W.melee&&!b.rlEnd){b.rlEnd=now+(W.rl||(W.st||.5)*WM[w].mag||2)*1000;bm(R,{t:'fx',id:b.id,k:'reload',w,x:+b.x.toFixed(2),z:+b.z.toFixed(2),y:0})}};
    if(!vis.length&&b.am<WM[w].mag*.4)rel();
    // الإطلاق: لازم يشوفه، وتمر ردة الفعل، وعنده طلقات. الصعب يطلق وهو ينسحب، السهل لا
    if(tg&&aimed&&!b.rlEnd&&(!b.hiding||A.fight||b.peeking||b.amb)&&now-Math.max(tm.since,b.lock)>=L.react&&now-(b.sht||0)>=60000/W.rpm&&(w!=='rpg'||td>(R.gg?5:8))&&(!W.melee||td<=W.reach+.5)&&now>=(b.pause||0)&&(!W.pel||td<14)&&(W.pel||W.rocket||W.melee||W.rpm>60||now-Math.max(tm.since,b.lock)>=L.react+(BOT_FEEL[w]||[1,.2])[1]*1000)){
      const iv=60000/W.rpm;let shots=0;b.sht=Math.max(b.sht||0,now-iv-66);
      while(now-b.sht>=iv&&b.am>0&&tg.al&&shots++<3){b.sht+=iv;b.am--;
      if(w==='rpg'){botRocket(R,b,tg,md,L,now);continue}
      bm(R,{t:'fx',id:b.id,k:'shot',w,x:+b.x.toFixed(2),z:+b.z.toFixed(2),y:0});
      const pc=W.melee?1:L.hit*(!W.pel&&!W.rocket&&W.rpm<=60?(td<8?.6:1.3):Math.min(1.4,.3+12/Math.max(td,6)))*(goal?.75:1)*botRecoil(b,w,td,b.sht)*(W.melee?1:botAimK(b,tg))*(tm.head&&!W.melee?.45:1);
      // الرأس بس طالع وثابت: كل طلقة تعلّمه يعدّل التصويب
      let pl=pc;if(tm.head&&!W.melee){const same=b.ln&&b.ln.id===tg.id&&Math.hypot(tg.x-b.ln.x,(tg.y||0)-b.ln.y,tg.z-b.ln.z)<.6&&b.ln.st===tg.st;
        if(!same)b.ln={id:tg.id,x:tg.x,y:tg.y||0,z:tg.z,st:tg.st,v:0};else pl=Math.max(pc,pc+([0,.35,.6,.85][b.bot]-pc)*b.ln.v);
        b.ln.v=Math.min(1,b.ln.v+1/([0,4,3,2][b.bot]*(W.rpm>=400?4:1)))}else b.ln=null;
      let n=0;for(let k=0;k<(W.pel||1);k++)if(Math.random()<pl)n++;
      if(n){b.bw=w;const dmg=W.dmg*n*rangeK(W,td)*zoneK(W,tm.head&&!W.melee?2:(r=>r>.95?2:r>.85?4:r>.7?3:1)(Math.random()))*(tg.bot?1:BOT_DMG);
        if(Number.isFinite(dmg)&&nade(R,b,tg,dmg,now))ggKill(R,b)}
      if(W.rpm>=400&&!W.melee){if(!(b.burst>0))b.burst=5+(Math.random()*5|0);   // دفعات 5-9، وبالقريب رش متواصل (من تدريب 1000 جولة مع الارتداد)
        if(--b.burst===0&&td>=16){b.pause=now+(250+Math.random()*250+L.react*.3)*.5;break}}}
      if(b.am<=0)rel()}
  }else b.hiding=0;
  {const moved=Math.hypot(b.x-(b.ox??b.x),b.z-(b.oz??b.z));b.ox=b.x;b.oz=b.z;
    b.idle=moved<.02&&![...b.mem.values()].some(m=>m.vis)&&!(b.cl&&b.cl.t0)?(b.idle||0)+1:0;
    if(b.idle===15){b.goal=null;b.wp=null;b.cover=null;b.coverT=0}
    if(b.idle>40&&!b.amb){const q=md.sp[Math.random()*md.sp.length|0];b.goal=[q[0],q[1]];b.goalT=now+6000;b.hiding=0;b.calm=now+4000;b.idle=0}
    if(b.idle>5&&!b.mem.size&&!b.amb){const open=a=>!wallBetween(md,[b.x,1.2,b.z],[b.x-Math.sin(a)*2.5,1.2,b.z+Math.cos(a)*2.5]);
      if(!open(b.yw))for(const d of[.8,-.8,1.6,-1.6,2.4,-2.4,3.14])if(open(b.yw+d)){b.yw+=d;break}}}
  const hs=b.hist||(b.hist=[]);hs.push({t:now,x:b.x,z:b.z,st:b.st});while(hs.length>2&&now-hs[0].t>1200)hs.shift();
  b.ls=now;
  if(R.sp&&R.sp.length&&b.cwW&&(b.am!==b.amS||now-(b.amT||0)>1000)){b.amS=b.am;b.amT=now;specAm(R,b.id,b.cwW,b.am|0,-1)}   // -1 = احتياطي البوت بلا حد
  sendS(R,{t:'s',id:b.id,x:+b.x.toFixed(2),z:+b.z.toFixed(2),y:+(b.y||0).toFixed(2),yw:-(b.yw||0),yc:1,pt:0,st:b.st,ts:now-R.t0,hp:b.al?Math.round(hpNow(b,now)):0})}
setInterval(()=>{const now=Date.now();for(const R of rooms.values()){if(!R.on||R.ph<2)continue;
  const md=mapData(R.map);if(!md||!md.sp.length)continue;
  for(const b of R.pl)if(b.bot&&b.im&&R.on)try{botTick(R,b,md,now)}catch(e){console.error('bot',e&&e.stack||e)}
  if(R.on&&R.uavs)for(const u of[...R.uavs])if(!u.o.im||!R.pl.includes(u.o))uavEnd(R,u,'e');
  if(R.on&&R.uavs)for(const u of R.uavs)if(now>=(u.next||0)){u.next=now+UV.pulse;uavPulse(R,u)}
  if(R.on&&R.helis&&R.helis.length)try{heliTick(R,md,now)}catch(e){console.error('heli',e&&e.stack||e)}}},66).unref();

wss.on('connection',(ws,req)=>{
  const ip=clientIp(req);if(!allowConn(ws,req,ip))return;
  let p={id:'p'+nid++,ws,pk:{b:'',g:'',r:''},n:'لاعب',t:0,x:0,z:-300,hp:100,ld:0,al:1,k:0,d:0,lh:0,ls:Date.now(),free:1,R:null,mc:0,rd:0,im:0,pm:0};
  ws.P=p;p.ip=ip;p.act=Date.now();
  const hsT=setTimeout(()=>{if(!(ws.P&&ws.P.R)){try{ws.terminate()}catch(e){}}},HS_MS);ws.once('close',()=>clearTimeout(hsT));   // اتصال ما انضم لغرفة خلال HS_MS يُقطع
  ws.on('message',raw=>{const RL=raw.length;if(++p.mc>200||!bud(p,'in',RL,Date.now(),300000))return;let m;try{m=JSON.parse(raw)}catch(e){return}if(!m||typeof m!=='object')return;
    if(RL>8192&&m.t!=='av'&&m.t!=='join')return;   // فقط join/av (يحملان الصورة) يتجاوزان 8KB؛ ميزانية 300KB/ث لكل اتصال
    if(m.t==='join'&&!p.R){p.v=m.v|0;if(p.v<MIN_PROTO)return send(p,{t:'err',m:'نسختك قديمة، حدّث اللعبة',c:'update',rj:m.rj?1:0})}
    if(m.t==='join'&&!ws.GPASS){   // بوابة الحساب: uid مربوط بحساب لازم معه توكن. رسائل ما بعد الانضمام تنتظر نتيجة البوابة وتنعاد بنفس الترتيب
      if(ws.GP)return;ws.GP=1;ws.GQ=[];
      gate(cleanU(m.uid),m.tok).then(rs=>{ws.GP=0;const q=ws.GQ;ws.GQ=null;if(ws.readyState!==1)return;
        if(rs==='ok'){ws.GPASS=1;try{ws.emit('message',raw)}finally{ws.GPASS=0}for(const x of q)ws.emit('message',x)}
        else send(p,{t:'err',m:'هذا الحساب مرتبط ببريد: سجّل دخولك من الإعدادات',c:'login',rj:m.rj?1:0})
      }).catch(e=>{ws.GP=0;ws.GQ=null;console.error('gate',e&&e.message||e);send(p,{t:'err',m:'الخدمة مشغولة، حاول بعد قليل',rj:m.rj?1:0})});return}
    if(ws.GP&&m.t!=='pg'){if(ws.GQ&&ws.GQ.length<8)ws.GQ.push(raw);return}
    if(m.t==='join'&&!p.R&&(m.rj||ghostOf(m))){const o=resume(p,m);   // rj = إعادة اتصال تلقائية. أو دخول عادي بالكود وحسابي له مكان محفوظ (التطبيق انقفل): يرجع لمكانه بدل "حسابك داخل الغرفة"
      if(o){p=o;ws.P=o;return}   // صار هذا الاتصال يمثّل اللاعب القديم
      if(m.code&&!rooms.get(String(m.code))){if(codeBlocked(p.ip))return;codeFail(p.ip);return send(p,{t:'err',m:'الغرفة غير موجودة',rj:1})}}
    try{handle(p,m)}catch(e){console.error('handler error',m&&m.t,e&&e.stack||e)}});
  ws.on('close',code=>{
    if(p.ws!==ws)return;   // اتصال قديم انستبدل: ما نسوي شي
    // إغلاق نظيف (1000/1001) = اللاعب ضغط خروج: يطلع فوراً. أي شي ثاني (1006: الجوال نام / الشبكة تغيّرت / التطبيق راح للخلفية) = انقطاع: نحفظ مكانه GRACE
    // وهو بالغرفة أو بالجولة (قبل كان بالجولة بس: بالغرفة يطلع فوراً وإذا كان لحاله تنحذف الغرفة وإعادة الاتصال تفشل)
    const R=p.R,clean=code===1000||code===1001;
    if(R&&!clean&&p.uk&&!p.gone&&(!R.on||p.im||p.spec)){const pp=p;
      if(!R.on){p.rd=0;lobby(R)}   // مو جاهز لين يرجع (الليدر يشوفه بإشعار "غير جاهز")
      p.gone=setTimeout(()=>{pp.gone=null;if(pp.ws===ws)leave(pp)},GRACE);return}
    leave(p)});
  ws.on('error',()=>{});
});
setInterval(()=>{wss.clients.forEach(ws=>{if(ws.P)ws.P.mc=0});for(const R of rooms.values())R.pl.forEach(p=>p.mc=0)},1000);   // يصفّر كل الاتصالات (كان بس اللي داخل غرفة فيتعطل من خرج منها)
setInterval(()=>wss.clients.forEach(ws=>{if(ws.dead){return ws.terminate()}ws.dead=1;ws.once('pong',()=>{ws.dead=0});try{ws.ping()}catch(e){}}),30000);
setInterval(()=>{const n=Date.now();for(const R of[...rooms.values()])if(!R.on)for(const p of[...R.pl])if(!p.bot&&n-(p.act||0)>IDLE_MS){send(p,{t:'kicked'});leave(p);try{p.ws.close()}catch(e){}}},30000).unref();   // لاعب خامل بالغرفة يُطرد (كان يحجز الغرفة للأبد)
srv.on('error',e=>{console.error('server error',e&&e.message||e);process.exit(1)});   // المنفذ مشغول وغيره: لا نبقى عملية ميتة
srv.listen(process.env.PORT||3000,'0.0.0.0',()=>console.log('up'));
