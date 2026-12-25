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
  incend:{arm:100,fuse:6000,r:2.6,spd:16,dur:4000,dps:27.5,fire:'sphere'},molotov:{arm:100,fuse:6000,r:3.6,spd:14,dur:6000,dps:20,fire:'floor'},flash:{fuse:1600,r:16,spd:16,dur:5.5}};   // spd = سرعة الرمي في اللعبة (grenades.gd THROW_SPEED / speed) — السيرفر يقبل لين هذي + دفعة الرفع 2.2 + هامش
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
const grReset=p=>{p.gi=p.R&&p.R.gg?{}:grStart(p);p.gl={};send(p,{t:'gi'})};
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
function klCheck(R){if(!R.on||R.gg||!(R.kl>0))return;
  const pm=R.pl.filter(x=>x.pm);let top=0;
  if(R.teams){const s=[0,0];pm.forEach(x=>{s[x.t]+=x.k|0});top=Math.max(s[0],s[1])}else for(const x of pm)top=Math.max(top,x.k|0);
  if(top>=R.kl)endRound(R)}
const GG=['smg','ar','ak74','r1','ak','r2','m249','snp','m200','mosin','benelli','remington','magnum','varyag','rpg','spear','knife'];
function ggKill(R,p){if(!R.gg||!R.on||!p.im)return;
  if((p.lv|0)>=GG.length-1){R.ggw=p;endRound(R);return}   // قتلها بالسكين: فاز
  p.lv=(p.lv|0)+1;p.wlk=[GG[p.lv]];p.am={};p.fs={};p.vb=0;p.rlw=0;p.cr=0;
  send(p,{t:'gw',w:GG[p.lv],lv:p.lv,n:GG.length});bm(R,{t:'gl',id:p.id,lv:p.lv},p)}
const IDX=path.join(__dirname,'index.html');
const srv=http.createServer((q,r)=>{
  if(q.url==='/healthz'){r.end('ok');return}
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
const SKINS=['Swat','Worker','Farmer'];
const cleanS=k=>SKINS.includes(k)?k:'';   // سكن مسموح فقط (القائمة نفسها بالعميل skin_data.gd)
// المهارات (البيركات): 3 ألوان، بيرك واحد بس لكل لون (b أزرق | g أخضر | r أحمر). السيرفر يقبل بس الأسماء اللي بهذا الجدول (مطابق لـ perk_data.gd)،
// وتتجمّد وقت بداية الجولة (p.pkl): ما أحد يقدر يزيد بيرك ثاني ولا يبدّل بيرك وسط الجولة. الباقي يشوف بيركك من info() فيطبّق تأثيره (الصمت المطبق: صوت الخطوات)
const PERKS={b:['quiet','mask','grit'],g:['tracker','reckless','vulture','ghost','cold','scramble','quickfix','charged'],r:['sneak','recover','vest','brave','slide','tactician','martyr','lungs']};   // الجدد: ghost/cold/scramble/charged/brave/slide/martyr/lungs تأثيرهم عند العميل | quickfix إسعاف سريع (vulture() تحت) | tactician خبير تكتيكي (grStart: قطعة تكتيكية زيادة)   // mask القناع التكتيكي (تأثيره عند اللاعب نفسه) | grit العزيمة: +25 نقطة لكل قتلة (killPts) | r: sneak المتسلل (سرعة +12% عند العميل فقط) | recover تعافٍ سريع (hpNow: تعافي +40%) | vest السترة الواقية (nade: -40% ضرر المتفجرات والنار)
const cleanPk=o=>{const r={b:'',g:'',r:''};if(o&&typeof o==='object')for(const c of['b','g','r'])if(typeof o[c]==='string'&&PERKS[c].includes(o[c]))r[c]=o[c];return r};
// ===== تقوية ضد الغش =====
// 1) تجهيز الأسلحة: العميل يرسل wl (قائمة أسماء) عند الانضمام أو بالغرفة، وتتجمّد عند go مثل البيركات (p.wlk). hit/rk تُرفض لسلاح مو بالتجهيز.
//    STRICT_LOADOUT=1 يرفض أي لاعب ما أرسل تجهيزه (شغّله بعد ما يتحدث العميل لإرسال wl)
const STRICT_LOADOUT=process.env.STRICT_LOADOUT!=='0';   // افتراضياً مفعّل (الغش بحذف wl). عطّله بـ STRICT_LOADOUT=0 لعملاء قدام ما يرسلون wl
const LIGHT=['knife','spear','magnum','varyag','rpg'];   // مطابق لـ weapons.gd: سلاح ثقيل واحد + خفيف واحد بس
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
    d={b:(j.boxes||[]).filter(a=>ok(a,7)),sp:(j.spawns||[]).filter(a=>ok(a,2))};let ex=0;for(const B of d.b)ex=Math.max(ex,Math.abs(B[0])+Math.max(B[3],B[5]),Math.abs(B[2])+Math.max(B[3],B[5]));for(const q of d.sp)ex=Math.max(ex,Math.abs(q[0]),Math.abs(q[1]));d.ext=Math.max(300,ex+150)}catch(e){console.warn('no map data for',n,'- wall/spawn checks off')}
  MAPD[n]=d;return d}
// مقطع (a→b) يخترق صندوق مدوّر حول Y؟ (slab test بعد تدوير النقاط لفضاء الصندوق). E تقليص بسيط حتى ما تنحسب الملامسة اختراق
function segBox(a,b,B){const E=.1,c=Math.cos(B[6]),s=Math.sin(B[6]);   // yaw بنفس اتجاه Godot (rotation.y): نحوّل النقطة للفضاء المحلي بمعكوس دورانه
  const L=q=>{const x=q[0]-B[0],z=q[2]-B[2];return[x*c-z*s,q[1]-B[1],x*s+z*c]},o=L(a),e=L(b);let t0=0,t1=1;
  for(let i=0;i<3;i++){const h=B[3+i]-E,d=e[i]-o[i];
    if(Math.abs(d)<1e-9){if(o[i]<-h||o[i]>h)return false}
    else{let u=(-h-o[i])/d,v=(h-o[i])/d;if(u>v){const t=u;u=v;v=t}t0=Math.max(t0,u);t1=Math.min(t1,v);if(t0>t1)return false}}
  return true}
const wallBetween=(md,a,b)=>{if(!md||!md.b.length)return false;for(const B of md.b)if(segBox(a,b,B))return true;return false};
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
const LD=R=>{const l=R.ld;return l&&(R.pl.includes(l)||(R.sp||[]).includes(l))?l:R.pl[0]};   // الليدر: R.ld (ممكن يكون مشاهد) وإلا أول لاعب
const LDMSG=new Set(['kick','vmute','lead','mode','cfg','go']);   // رسائل الليدر: تمر حتى لو هو مشاهد
const info=R=>R.pl.map(p=>({id:p.id,n:p.n,t:p.t,s:p.s,r:p.rd?1:0,vm:p.vm?1:0,a:p.a|0,gv:p.gv||'',sk:p.sk||'',pk:p.pkl||p.pk||{b:'',g:'',r:''},lv:p.lv|0}));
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
function recordRound(R,list){if(list.length<2)return;if(new Set(list.map(p=>p.ip)).size<STATS_MIN_IPS)return;const cap=capK(R,Date.now()),win=new Set();
  if(R.gg){if(R.ggw&&list.includes(R.ggw))win.add(R.ggw)}
  else if(R.teams){const s=[0,0];list.forEach(p=>{s[p.t]+=p.k|0});if(s[0]!==s[1]){const wt=s[0]>s[1]?0:1;list.forEach(p=>{if(p.t===wt)win.add(p)})}}
  else{const mx=Math.max(...list.map(p=>p.k|0)),top=list.filter(p=>(p.k|0)===mx);if(mx>0&&top.length===1)win.add(top[0])}
  list.forEach(p=>{addRound(p,win.has(p),cap);sendStats(p)})}
const lobbyNow=R=>{R.lq=0;R.lt=Date.now();if(!R.pl.length)return;picsAll(R);bcast(R,{t:'lobby',pl:info(R),teams:R.teams,gg:R.gg|0,op:R.op|0,kl:R.gg?0:(R.kl|0),host:LD(R).id,sp:(R.sp||[]).map(x=>({id:x.id,n:x.n,i:x.si,vm:x.vm?1:0})),code:R.code,map:R.map,tm:R.tm,on:R.on})};
// تجميع رسائل الغرفة: أقصى رسالة كل LOBBY_MS (كل رسالة تحمل صور كل اللاعبين: كانت تضخّم عرض النطاق)
const spHp=(R,p,hp)=>{if(!R||!R.sp||!R.sp.length)return;const m=JSON.stringify({t:'ph',id:p.id,hp:Math.max(0,Math.min(100,Math.round(hp))),rg:p.pkl&&p.pkl.r==='recover'?1.4:1});R.sp.forEach(x=>sendRaw(x,m))};   // صحة لاعب للمشاهدين (التعافي يحسبه المشاهد بنفس معادلة hpNow)
const specSync=(T,o)=>{if(!T.on)return;lobbyNow(T);const now=Date.now();   // مشاهد دخل/رجع وسط الجولة: يشوف الجولة مباشرة (ما ينتظر ولا ينحسب)
  send(o,{t:'resume',map:T.map,tm:T.tm,teams:T.teams,gg:T.gg|0,op:T.op|0,lad:T.gg?GG:undefined,pl:info(T).map((q,i)=>({...q,k:T.pl[i].k|0,d:T.pl[i].d|0,w:T.pl[i].cw||'',hp:T.pl[i].al?Math.round(hpNow(T.pl[i],now)):0})),kl:T.gg?0:(T.kl|0),left:T.tg?Math.max(0,Math.round((T.tg+T.tm*1000-now)/1000)):T.tm,...(T.ph===1?{pre:1}:{})})};
const lobby=R=>{const w=LOBBY_MS-(Date.now()-(R.lt||0));if(w<=0){clearTimeout(R.lqt);lobbyNow(R)}else if(!R.lq){R.lq=1;R.lqt=setTimeout(()=>lobbyNow(R),w)}};
// vulture النابش الجشع: قتلة = +50 صحة فوراً (مرة كل ثانيتين). نزيد الصحة الأساسية p.hp بدون ما نلمس p.ld فما يتأخر التعافي. الذخيرة عند العميل
// الذخيرة الإجمالية: لكل سلاح، عدد الطلقات الممكنة بالحياة الواحدة = مخزن + احتياطي البداية (نفس حساب العميل: 4 مخازن ×1.15، والشداقن/آر بي جي أرقام ثابتة) + مكافأة النابش الجشع. تتصفّر مع كل ظهور/جولة. بدون عدّ التعبئات لأن الشداقن تتعبأ خرطوشة خرطوشة. وضع لعبة الأسلحة: بلا حد
const RSV=w=>WP[w].res??Math.round(WM[w].mag*4*1.15);
const shotCap=(p,w)=>{const m=WM[w].mag,r=RSV(w),v=p.vb|0;return m+r+v*(m+Math.ceil(r*.2)+1)};
function vulture(p,now){if(p.pkl&&p.pkl.g==='vulture')p.vb=(p.vb|0)+1;if(!(p.pkl&&(p.pkl.g==='vulture'||p.pkl.g==='quickfix'))||!p.al||now-(p.vt||0)<2000)return;p.vt=now;p.hp=Math.min(100,p.hp+50);send(p,{t:'hl',hp:Math.round(hpNow(p,now))});spHp(p.R,p,hpNow(p,now))}
const hpNow=(p,t)=>Math.min(100,p.hp+25*(p.pkl&&p.pkl.r==='recover'?1.4:1)*Math.max(0,(t-p.ld-5000)/1000));   // recover تعافٍ سريع: +40%
// ضرر قنبلة: نفس منطق الإصابة (صحة + قتل + إعادة ظهور). الانتحار ما يحسب قتلة
function nade(R,p,tg,dmg,now,ty){   // يرجع 1 لو الضربة قتلت خصم (للسلّم بطور لعبة الأسلحة)
  if(p.pr||tg.pr||!Number.isFinite(dmg)||dmg<=0)return 0;const was=tg.al;nade0(R,p,tg,dmg,now,ty);return was&&!tg.al&&tg!==p?1:0}
function nade0(R,p,tg,dmg,now,ty){const t0=R.t0;   // ty: 'x' متفجرات (frag/mine) | 'f' نار (مولوتوف/حارقة) | بدون = ضرر عادي (اصطدام مباشر). السترة الواقية (vest) تنقص 40% من x و f
  if((ty==='x'||ty==='f')&&tg.pkl&&tg.pkl.r==='vest')dmg*=.6;
  tg.hp=hpNow(tg,now)-dmg;tg.ld=now;spHp(R,tg,tg.hp);
  if(tg.hp<=0){tg.hp=0;tg.al=0;tg.d++;if(tg!==p){p.k++;p.pts=(p.pts|0)+killPts(p);vulture(p,now)}grClear(R,tg);
    send(tg,{t:'hp',hp:0});if(tg!==p)send(p,{t:'hm',head:0,kill:1});
    bm(R,{t:'die',id:tg.id,by:tg===p?'':p.id});if(tg!==p)klCheck(R);
    setTimeout(()=>{if(tg.R===R&&R.on&&R.t0===t0&&tg.im){tg.al=1;tg.hp=100;tg.ld=0;spHp(R,tg,100);tg.free=1;tg.am={};tg.fs={};tg.vb=0;tg.cr=0;tg.rlw=0;tg.st=0;tg.hist=[];gearRespawn(R,tg);grReset(tg)}},3000)}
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
function startGo(R){const t0=R.t0,now=Date.now();clearTimeout(R.pt);R.ph=2;R.tg=now;
  const ord=R.pl.filter(x=>x.im&&x.rdy).sort((a,b)=>a.s-b.s);R.ord=ord.map(x=>x.id);   // ترتيب ثابت (حسب المربع): الفريق الأول ثم الثاني. العملاء يحسبون مكانهم منه
  for(const x of ord){   // كل شي يتصفّر عند go: صحة، قتلات، نقاط، ذخيرة، قنابل
    x.go=1;x.gst=now;x.tp=now+TP_GRACE;x.hp=100;x.ld=0;x.al=1;x.k=0;x.d=0;x.pts=0;x.lh=0;x.am={};x.fs={};x.vb=0;x.cr=0;x.rlw=0;x.rk=null;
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
function endRound(R){if(!R.on)return;R.on=0;clearTm(R);R.ph=0;
  if(R.gg&&!R.ggw){const pm=R.pl.filter(p=>p.pm);if(pm.length){const mx=Math.max(...pm.map(p=>p.lv|0)),top=pm.filter(p=>(p.lv|0)===mx);if(top.length===1&&mx>0)R.ggw=top[0]}}   // انتهى الوقت: الفائز أعلى درجة (لو واحد)
  if(R.tl0&&Date.now()-R.tl0>=20000)recordRound(R,R.pl.filter(p=>p.pm));   // جولات أقصر من 20ث ما تُحسب (منع زرع الإحصائيات)
  const m={t:'end',teams:R.teams,gg:R.gg|0,win:R.ggw?R.ggw.id:'',rows:R.pl.filter(p=>p.pm).map(p=>({id:p.id,n:p.n,t:p.t,k:p.k,d:p.d,pt:p.pts|0,a:p.a|0,gv:p.gv||'',lv:p.lv|0}))};
  picsAll(R);
  (R.sp||[]).forEach(x=>send(x,m));
  R.pl.forEach(p=>{if(p.im)send(p,m);p.im=0;p.pm=0;p.rd=0;p.pkl=null;p.pr=0;p.rdy=0;p.go=0;p.tp=0});R.ggw=null;   // الكل يرجع للغرفة وكل واحد لازم يستعد من جديد
  lobby(R)}
// لاعب طلع من الجولة (خروج للغرفة أو انقطع): نبلّغ اللي داخل القيم، وإذا ما بقي إلا واحد تنتهي بعد 3 ثواني
function out(R,p){if(!R.on||!p.im)return;grClear(R,p);p.im=0;p.rd=0;
  const rem=act(R).length,last=rem<2?1:0;
  bm(R,{t:'left',id:p.id,n:p.n,rem,last});if(R.ph===1)preCheck(R);   // اللي طلع كان آخر واحد ننتظره؟
  if(last){const t0=R.t0;setTimeout(()=>{if(R.on&&R.t0===t0&&act(R).length<2)endRound(R)},3000)}}
function leave(p){const R=p.R;if(!R)return;if(p.spec){if(R.ld===p)R.ld=null;R.sp=R.sp.filter(x=>x!==p);p.spec=0;p.R=null;lobby(R);return}if(R.on&&p.pm){if(R.ph===3)addRound(p,false,capK(R,Date.now()));p.pm=0}   // الخروج قبل live ما يُحسب خسارة
  out(R,p);p.R=null;R.pl=R.pl.filter(x=>x!==p);if(R.ld===p)R.ld=null;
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
  send(o,{t:'joined',id:o.id,rj:1,on:T.on?1:0,im:o.im?1:0,al:o.al?1:0,hp:Math.round(hpNow(o,now)),k:o.k|0,d:o.d|0});
  lobby(T);
  if(o.spec)specSync(T,o);
  sendPics(T,o);
  if(T.on&&o.im)send(o,{t:'resume',map:T.map,tm:T.tm,teams:T.teams,gg:T.gg|0,op:T.op|0,lv:o.lv|0,w:T.gg?GG[o.lv|0]:undefined,lad:T.gg?GG:undefined,pl:info(T).map((q,i)=>({...q,k:T.pl[i].k|0,d:T.pl[i].d|0,hp:T.pl[i].al?Math.round(hpNow(T.pl[i],now)):0})),left:T.tg?Math.max(0,Math.round((T.tg+T.tm*1000-now)/1000)):T.tm,...(needPre(T,o)?{pre:1}:{})});
  sendStats(o);return o}
function handle(p,m){
  const now=Date.now(),R=p.R,t0=R&&R.t0;
  if(m.t!=='pg')p.act=now;
  if(m.t==='pg'){if(typeof m.c==='number')send(p,{t:'pg',c:m.c});return}
  if(m.t==='join'){
    if(R)return;if(!joinOK(p.ip,now))return send(p,{t:'err',m:'محاولات كثيرة، انتظر قليلاً'});p.n=cleanN(m.n)||'لاعب';p.a=cleanA(m.a);setG(p,cleanG(m.g));p.sk=cleanS(m.sk);p.pk=cleanPk(m.pk);p.wl=cleanWl(m.wl);p.wlk=null;p.uk=cleanU(m.uid);
    let T,asSpec=0;
    if(m.code){if(codeBlocked(p.ip))return send(p,{t:'err',m:'محاولات كثيرة، انتظر قليلاً'});T=rooms.get(String(m.code));if(!T){codeFail(p.ip);return send(p,{t:'err',m:'الغرفة غير موجودة'})}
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
  if(m.t==='rtc'){if(typeof m.to!=='string'||!m.d||typeof m.d!=='object'||Array.isArray(m.d)||!Object.keys(m.d).every(k=>RTC_K[k]&&typeof m.d[k]===RTC_K[k]))return;const tg=R.pl.find(x=>x.id===m.to)||(R.sp||[]).find(x=>x.id===m.to);if(!tg||tg===p||(R.on&&(p.spec||tg.spec))||thr(p,'rtc:'+tg.id,25,now))return;   // حد الرسائل لكل هدف (كان واحد لكل المرسل فيقطع الصوت عند 8 لاعبين)
    if(p.vm&&m.d.v!==undefined)return;   // الليدر كاتم صوته: ما يوصل منه أي صوت
    const sd=JSON.stringify(m.d);if(sd.length>3000||!bud(p,'rb',sd.length,now,RTC_OUT)||!bud(tg,'ri',sd.length,now,RTC_IN))return;send(tg,{t:'rtc',from:p.id,d:m.d});return}
  if(m.t==='av'){clearTimeout(p.avt);const ap=()=>{if(!p.R)return;p.a=cleanA(m.a);setG(p,cleanG(m.g));if(!p.R.on)lobby(p.R)};if(thr(p,'av',1000,now))p.avt=setTimeout(ap,1000);else ap();return}   // تغيير سريع ما ينرمي: يتطبق آخر واحد
  if(m.t==='wl'){if(R.on)return;p.wl=cleanWl(m.wl);return}   // تجهيز الأسلحة: بس بالغرفة قبل الجولة
  if(m.t==='pk'){if(thr(p,'pk',300,now))return;if(R.on)return;p.pk=cleanPk(m.pk);lobby(R);return}   // تغيير البيركات: بس بالغرفة قبل الجولة (أثناء الجولة مرفوض)
  if(m.t==='sk'){if(thr(p,'sk',300,now))return;p.sk=cleanS(m.sk);if(!R.on)lobby(R);return}   // تغيير السكن (يظهر عند الباقين بالجولة الجاية)
  // ===== المشاهدين: خارج R.pl (ما ينحسبون بأي شي)، يستقبلون بس
  if(p.R&&p.spec&&!(LD(p.R)===p&&LDMSG.has(m.t))){const S=p.R;if(m.t==='slot'&&!S.on&&S.pl.length<MAXP){S.sp=S.sp.filter(x=>x!==p);p.spec=0;p.s=(Number.isInteger(m.s)&&m.s>=0&&m.s<MAXP&&!S.pl.some(x=>x.s===m.s))?m.s:pickSlot(S);p.t=p.s<PER?0:1;p.rd=0;p.im=0;p.pm=0;S.pl.push(p);lobby(S)}
    else if(m.t==='spec'&&!S.sp.some(x=>x.si===(m.i|0))&&m.i>=0&&m.i<SPMAX){p.si=m.i|0;lobby(S)}return}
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
  if(m.t==='lead'&&LD(R)===p&&!R.on){if(thr(p,'lead',500,now))return;const tg=R.pl.find(x=>x.id===m.id);if(!tg||tg===p)return;R.pl=[tg,...R.pl.filter(x=>x!==tg)];R.ld=tg;p.rd=0;tg.rd=0;lobbyNow(R);return}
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
  if(m.t==='go'&&LD(R)===p&&!R.on){
    if(m.gg!=null)R.gg=m.gg?1:0;if(R.gg){R.teams=0;R.op=0}
    if(m.op!=null)R.op=m.op&&!R.gg?1:0;
    if(R.pl.length<2)return send(p,{t:'warn',m:p.spec?'تحتاج لاعبين اثنين على الأقل ضد بعض (انت مشاهد)':'تحتاج لاعبين اثنين على الأقل'});
    const nr=R.pl.filter(x=>x!==p&&!x.rd).map(x=>x.n);if(nr.length)return bcast(R,{t:'nr',n:nr});   // كل ضغطة: الكل يشوف مين مو جاهز
    if(R.teams&&!(R.pl.some(x=>x.s<PER)&&R.pl.some(x=>x.s>=PER)))return send(p,{t:'warn',m:'لازم يكون لاعب واحد على الأقل بكل فريق'});
    if(validMap(m.map))R.map=m.map;
    R.tm=Math.max(30,Math.min(7200,+m.tm||R.tm||120));R.on=1;R.t0=now;
    R.pl.forEach(x=>{x.hp=100;x.ld=0;x.al=1;x.k=0;x.d=0;x.pts=0;x.free=1;x.lh=0;x.im=1;x.pm=1;x.rd=0;x.am={};x.fs={};x.vb=0;x.cr=0;x.rlw=0;x.pkl=Object.assign({},x.pk);x.wlk=x.wl?x.wl.slice():null;x.gi=R.gg?{}:grStart(x);x.lv=0;if(R.gg)x.wlk=[GG[0]];x.gl={};x.glt=0;x.st=0;x.hist=[];x.gq=null;x.gu=0;x.gwin=GEAR_START;x.pr=PRE?1:0;x.rdy=0;x.go=0;x.tp=0});   // بيركات الجولة تتجمّد هنا
    R.ph=PRE?1:3;R.tg=PRE?0:now;R.tl0=PRE?0:now;R.ord=null;
    picsAll(R);bcast(R,{t:'start',map:R.map,tm:R.tm,teams:R.teams,gg:R.gg|0,op:R.op|0,lad:R.gg?GG:undefined,pl:info(R),...(PRE?{pre:1}:{})});
    if(PRE)armPre(R);else R.timer=setTimeout(()=>endRound(R),R.tm*1000);return}
  if(!R.on||!p.im)return;
  // قبل live: لا ضرر ولا قنابل ولا صواريخ (العميل ما يرسلها أصلاً، وهذا حماية من الغش)، وطلقات التجربة ما تقفل مهلة تبديل العتاد
  if(p.pr&&(m.t==='hit'||m.t==='rk'||m.t==='rb'||m.t==='gr'||m.t==='gh'||m.t==='gb'||m.t==='gf'||m.t==='gs'))return;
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
    if(R.op||gearOpen(p,now)){p.gq=null;gearApply(R,p,g);grReset(p)}else{p.gq=g;send(p,{t:'gear',n,q:1})}
    return}
  if(m.t==='s'&&p.al){
    let{x,z,yw,pt,st}=m;if(![x,z,yw,pt].every(Number.isFinite))return;
    const ts=Number.isFinite(m.ts)?Math.max(0,Math.min(2147483647,Math.floor(m.ts))):0;   // ساعة المرسل (مللي ثانية): تُمرَّر كما هي لتنعيم حركة اللاعبين عند المستقبل
    {const mdE=mapData(R.map),EX=mdE&&mdE.ext||1500;yw=Math.max(-1e3,Math.min(1e3,yw));pt=Math.max(-1e3,Math.min(1e3,pt));x=Math.max(-EX,Math.min(EX,x));z=Math.max(-EX,Math.min(EX,z))}   // حدود العالم + منع أرقام ضخمة
    let y=Number.isFinite(m.y)?Math.max(0,Math.min(30,m.y)):0;
    // بعد go الجوال ينقل نفسه لنقطة الظهور المحسوبة عنده من ord: نقبل بس نقاط الظهور الحقيقية (بدون فحص سرعة/جدران)، ونتجاهل المواقع القديمة اللي كانت بالطريق
    if(p.tp>now){const md=mapData(R.map);let ok=1;
      if(md&&md.sp.length){ok=0;for(const q of md.sp)if(Math.hypot(q[0]-x,q[1]-z)<=SPAWN_R){ok=1;break}}
      if(!ok)return;
      p.free=0;p.x=x;p.z=z;p.y=y;p.ls=now;p.tk=4;p.vio=0;p.st=0;p.hist=[{t:now,x,z,st:0}];
      sendS(R,{t:'s',id:p.id,x:+x.toFixed(2),z:+z.toFixed(2),y:+y.toFixed(2),yw,pt,st:0,ts,hp:Math.round(hpNow(p,now))},p);return}
    // التجميد قبل live: ممنوع التحرك أكثر من 1.5م عن نقطة الظهور (قبل هذا الفحص الحركة كانت مسموحة)
    if(R.ph===2&&p.go&&p.pr&&!p.free&&p.tp<=now&&Math.hypot(x-p.x,z-p.z)>1.5){send(p,{t:'fix',x:+p.x.toFixed(2),z:+p.z.toFixed(2)});return}
    let fix=0;
    // أول موقع بعد الظهور/بداية الجولة لازم يكون قرب نقطة ظهور حقيقية (لو بيانات الخريطة موجودة) وإلا نرجّعه لأقرب وحدة
    if(p.free){const md=mapData(R.map);if(md&&md.sp.length){let bd=1e9,bx=0,bz=0;for(const q of md.sp){const d=Math.hypot(q[0]-x,q[1]-z);if(d<bd){bd=d;bx=q[0];bz=q[1]}}if(bd>SPAWN_R){x=bx;z=bz;fix=1}}}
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
  if(m.t==='cw'){if(typeof m.w!=='string'||!has(WP,m.w)||thr(p,'cw',80,now))return;p.cw=m.w;if(R.sp&&R.sp.length){const j=JSON.stringify({t:'cw',id:p.id,w:m.w});R.sp.forEach(x=>sendRaw(x,j))}return}
  if(m.t==='fx'&&p.al){
    if(!FXK.includes(m.k))return;
    if(m.k==='shot'||m.k==='reload'||m.k==='shell'){const w=has(WM,m.w)?m.w:'ar',Wm=WM[w],am=p.am||(p.am={}),sg=!!(WP[w]&&WP[w].pel);
      // الشوتقن يعبّي خرطوشة خرطوشة: كل خرطوشة تدخل (fx 'shell' من العميل) تزيد المخزن عند السيرفر، وما فيه قفل تعبئة (الرمي في نص التعبئة يشتغل بالخرطوش اللي دخل)
      if(m.k==='shell'){if(sg&&now-(p.rsl||0)>=(Wm.st||.4)*600){p.rsl=now;const l=am[w]==null?Wm.mag:am[w];am[w]=Math.min(Wm.mag,l+1)}return}
      if(m.k==='reload'){if(!sg&&(!p.rlw||now>=p.rlt)){p.rlw=w;p.rlt=now+Wm.rl*850}}
      else{if(p.rlw&&now>=p.rlt){am[p.rlw]=WM[p.rlw].mag;p.rlw=0}
        const left=am[w]==null?Wm.mag:am[w];
        if(!(p.rlw===w&&now<p.rlt)&&left>0&&(R.gg||R.op||Wm.mag>=9999||((p.fs||(p.fs={}))[w]|0)<shotCap(p,w))){if(!R.op)am[w]=left-1;(p.fs||(p.fs={}))[w]=((p.fs||{})[w]|0)+1;if(sg){p.sb=WP[w].pel;p.sbw=w;p.sbt=now}else p.cr=Math.min(10,(p.cr||0)+1)}}}
    const w=has(WP,m.w)?m.w:'ar',gap=m.k==='shot'?60000/WP[w].rpm*.5:120;
    p.fxl=p.fxl||{};if(now-(p.fxl[m.k]||0)<gap)return;p.fxl[m.k]=now;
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
    bm(R,{t:'gx',id:p.id,gid:m.gid|0,k:g.k,x:+bx.toFixed(2),y:+by.toFixed(2),z:+bz.toFixed(2)},p);
    if(G.fire){g.fire={x:bx,y:by,z:bz,end:now+G.dur,last:0,n:{}};return}   // النار: الضرر يجي لاحقاً من رسائل gf (كل نص ثانية)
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
  if(m.t==='rb'){
    const g=p.rk&&p.rk[m.rid|0];if(!g||g.done)return;
    const el=now-g.t;if(el<0||el>RK.life+1500)return;
    const bx=+m.x,by=+m.y,bz=+m.z;if(![bx,by,bz].every(Number.isFinite)||by<-3||by>30)return;
    if(Math.hypot(bx-g.x,bz-g.z)>RK.spd*(el/1000+.3)+3)return;
    {const hl=Math.hypot(g.dx,g.dz);if(hl>.2){const ux=g.dx/hl,uz=g.dz/hl,vx=bx-g.x,vz=bz-g.z,al=vx*ux+vz*uz,pp=Math.abs(vx*uz-vz*ux);if(al<-2||pp>3+.05*Math.max(0,al))return}   // الصاروخ يمشي بخط اتجاه الإطلاق (الجاذبية رأسية بس)
      if(wallBetween(mapData(R.map),[g.x,g.y,g.z],[bx,by,bz]))return}
    g.done=1;let kc=0;
    bm(R,{t:'rx',id:p.id,rid:m.rid|0,x:+bx.toFixed(2),y:+by.toFixed(2),z:+bz.toFixed(2)},p);
    const ids=Array.isArray(m.hits)?[...new Set(m.hits)].slice(0,8):[];
    for(const id of ids){
      const tg=R.pl.find(x=>x.id===id);if(!tg||!tg.im||!tg.al||tg.pr)continue;
      if(tg!==p&&R.teams&&tg.t===p.t)continue;
      const d=Math.hypot(tg.x-bx,tg.z-bz,bodyY(tg)-by);if(d>RK.r+1.5)continue;
      if(wallBetween(mapData(R.map),[bx,by,bz],[tg.x,bodyY(tg),tg.z]))continue;
      let dmg=0;for(const t of RK.tiers)if(d<=t[0]){dmg=t[1];break}
      if(dmg>0&&nade(R,p,tg,dmg,now,'x'))kc=1}
    if(kc)ggKill(R,p);   // قتلة صاروخ تقدّم السلّم بطور لعبة الأسلحة (كان اللاعب يعلق عند درجة RPG)
    return}
  if(m.t==='hit'&&p.al){
    const tg=R.pl.find(x=>x.id===m.id);if(!tg||tg===p||!tg.al||!tg.im||tg.pr)return;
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
      dmg=W.dmg*(W.pel?pn:1)*rangeK(W,dist)*zoneK(W,zn);   // الضرر = ضرر السلاح × (عدد الخرطوش اللي أصابت للشوتقن، m.n) × نقص المسافة × منطقة الجسم
    if(!Number.isFinite(dmg)||dmg<=0)return;
    tg.hp=hpNow(tg,now)-dmg;tg.ld=now;spHp(R,tg,tg.hp);
    if(tg.hp<=0){tg.hp=0;tg.al=0;p.k++;p.pts=(p.pts|0)+killPts(p);vulture(p,now);tg.d++;grClear(R,tg);
      send(tg,{t:'hp',hp:0});send(p,{t:'hm',head:hd,kill:1});bm(R,{t:'die',id:tg.id,by:p.id});ggKill(R,p);klCheck(R);
      setTimeout(()=>{if(tg.R===R&&R.on&&R.t0===t0&&tg.im){tg.al=1;tg.hp=100;tg.ld=0;spHp(R,tg,100);tg.free=1;tg.am={};tg.fs={};tg.vb=0;tg.cr=0;tg.rlw=0;tg.st=0;tg.hist=[];gearRespawn(R,tg);grReset(tg)}},3000)}
    else{send(tg,{t:'hp',hp:Math.round(tg.hp)});send(p,{t:'hm',head:hd,kill:0})}}
}
setInterval(()=>wss.clients.forEach(ws=>{if(ws.P)flushS(ws.P)}),33);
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
setInterval(()=>{const n=Date.now();for(const R of[...rooms.values()])if(!R.on)for(const p of[...R.pl])if(n-(p.act||0)>IDLE_MS){send(p,{t:'kicked'});leave(p);try{p.ws.close()}catch(e){}}},30000).unref();   // لاعب خامل بالغرفة يُطرد (كان يحجز الغرفة للأبد)
srv.on('error',e=>{console.error('server error',e&&e.message||e);process.exit(1)});   // المنفذ مشغول وغيره: لا نبقى عملية ميتة
srv.listen(process.env.PORT||3000,'0.0.0.0',()=>console.log('up'));
