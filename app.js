import{body,compare,order,pick,crop,leading,check,attitude,rise,HEIGHT,find}from'./coach.js';
const $=i=>document.getElementById(i),video=$('video'),over=$('over'),ctx=over.getContext('2d');
let pref={lang:'th',auto:true,style:'natural',face:'environment',pose:'auto'};
try{Object.assign(pref,JSON.parse(localStorage.getItem('posecam')||'{}'))}catch{}
if(!TEXT[pref.lang])pref.lang='th';if(!STYLES.some(s=>s.id===pref.style))pref.style='natural';if(pref.pose!=='auto'&&!POSES.some(p=>p.id===pref.pose))pref.pose='auto';
const keep=()=>{try{localStorage.setItem('posecam',JSON.stringify(pref))}catch{}};
const t=k=>TEXT[pref.lang][k]??k;
let stream=null,running=false,pose=null,flipped=false,autoPose=null,ai=null,aiMode='',aiFail=false,raw=null,gamma=1,shotUrl='',problem='',reason=[],downloads=null;

/* ---------- drawing ---------- */
function limbs(c,p,u,width){ // u = pixels per frame unit
  const r=Math.hypot(p.eye[0]-(p.s[0][0]+p.s[1][0])/2,p.eye[1]-p.s[0][1])*u,P=q=>[q[0]*u,q[1]*u];
  const line=(a,b,w)=>{c.lineWidth=Math.max(.5,w*r-width);c.beginPath();c.moveTo(...P(a));c.lineTo(...P(b));c.stroke()};
  c.lineCap=c.lineJoin='round';
  for(const i of[0,1]){line(p.h[i],p.k[i],.62);line(p.k[i],p.a[i],.46)}
  c.beginPath();const n=(p.s[1][0]-p.s[0][0])*.14;for(const q of[[p.s[0][0]+n,p.s[0][1]+n*.7],[p.s[1][0]-n,p.s[1][1]+n*.7],p.h[1],p.h[0]])c.lineTo(...P(q));c.closePath();c.lineWidth=Math.max(.5,.62*r-width);c.stroke();c.fill();
  const[ex,ey]=P(p.eye);c.lineWidth=Math.max(.5,.3*r-width);c.beginPath();c.moveTo(ex,ey);c.lineTo(ex,(p.s[0][1]+.02)*u);c.stroke();
  c.beginPath();c.ellipse(ex,ey-.06*r,Math.max(1,.46*r-width/2),Math.max(1,.62*r-width/2),0,0,7);c.fill();
  const m=(p.s[0][0]+p.s[1][0])/2*u,sy=p.s[0][1]*u,sw=(p.s[1][0]-p.s[0][0])*u*.42;c.lineWidth=Math.max(.5,.2*r-width);c.beginPath();c.moveTo(m,sy-.36*r);c.lineTo(m+sw,sy-.08*r);c.lineTo(m-sw,sy-.08*r);c.closePath();c.stroke();c.fill();
  for(const i of[0,1]){line(p.s[i],p.e[i],.36);line(p.e[i],p.w[i],.3)}
}
const tmp=document.createElement('canvas');
function outline(c,p,W,H,color,lw){
  tmp.width=W;tmp.height=H;const g=tmp.getContext('2d');g.strokeStyle=g.fillStyle=color;limbs(g,p,W/3,0);
  g.globalCompositeOperation='destination-out';limbs(g,p,W/3,lw*2);
  g.globalCompositeOperation='source-over';g.lineCap='round';g.globalAlpha=.75;g.lineWidth=lw*.8;
  for(const i of[0,1]){g.beginPath();for(const q of[p.s[i],p.e[i],p.w[i]])g.lineTo(q[0]*W/3,q[1]*W/3);g.stroke()}
  c.drawImage(tmp,0,0)}
function grid(c,W,H,lw){c.strokeStyle='#ffffffb8';c.lineWidth=lw;c.beginPath();for(const f of[1/3,2/3]){c.moveTo(W*f,0);c.lineTo(W*f,H);c.moveTo(0,H*f);c.lineTo(W,H*f)}c.stroke()}
function arrow(c,x,y,ang,L,color){c.save();c.translate(x,y);c.rotate(ang);c.strokeStyle=color;c.lineWidth=L*.13;c.lineCap=c.lineJoin='round';c.beginPath();c.moveTo(-L/2,0);c.lineTo(L/2,0);c.moveTo(L*.2,-L*.27);c.lineTo(L/2,0);c.lineTo(L*.2,L*.27);c.stroke();c.restore()}
function label(c,s,x,y,k){c.font=`700 ${15*k}px "IBM Plex Sans Thai","Noto Sans Lao",sans-serif`;const w=c.measureText(s).width+18*k,h=27*k;x=Math.max(6*k,Math.min(c.canvas.width-w-6*k,x-w/2));
  c.fillStyle='#ffd964';c.beginPath();c.roundRect(x,y-h/2,w,h,h/2);c.fill();c.fillStyle='#2b1408';c.textBaseline='middle';c.fillText(s,x+9*k,y+k)}
let lines=[],linesAt=0,focusAt=0,focusPt=null,tapAt=-1e9;
const lg=Object.assign(document.createElement('canvas'),{width:144,height:192}).getContext('2d',{willReadFrequently:true});
function findLines(b,now){if(now-linesAt<700)return;linesAt=now;lg.save();if(pref.face==='user'){lg.translate(144,0);lg.scale(-1,1)}lg.drawImage(small,0,0,144,192);lg.restore();
  const next=leading(lg.getImageData(0,0,144,192).data,b);
  // Show a line only when two looks in a row agree, so that it does not jump about.
  for(const n of next){const o=lines.find(l=>l.side===n.side);n.seen=o&&Math.abs(o.from[1]-n.from[1])<.35&&Math.abs(o.to[1]-n.to[1])<.35?o.seen+1:0}lines=next}
// Ask the camera to focus and meter on the face (or the tapped point), where the phone allows it.
function focusOn(pt,now){const tr=stream?.getVideoTracks()[0];if(!tr?.getCapabilities||now-focusAt<1500||focusPt&&Math.hypot(pt[0]-focusPt[0],pt[1]-focusPt[1])<.3)return;focusAt=now;focusPt=pt;
  try{const cap=tr.getCapabilities(),vw=video.videoWidth,vh=video.videoHeight,[x,y,w,h]=box(vw,vh),fx=pref.face==='user'?1-pt[0]/3:pt[0]/3,a={};
    if(tr.getSettings&&'pointsOfInterest'in(navigator.mediaDevices.getSupportedConstraints?.()??{}))a.pointsOfInterest=[{x:(x+fx*w)/vw,y:(y+pt[1]/4*h)/vh}];
    if(cap.focusMode?.includes('continuous'))a.focusMode='continuous';if(cap.exposureMode?.includes('continuous'))a.exposureMode='continuous';
    if(Object.keys(a).length)tr.applyConstraints({advanced:[a]}).catch(()=>{})}catch{}}
function bracket(p,s,k,col){const u=over.width/3,x=p[0]*u,y=p[1]*u,q=s*.35;ctx.strokeStyle=col;ctx.lineWidth=2.5*k;ctx.lineCap='round';ctx.beginPath();for(const[i,j]of[[-1,-1],[1,-1],[1,1],[-1,1]]){ctx.moveTo(x+i*s,y+j*(s-q));ctx.lineTo(x+i*s,y+j*s);ctx.lineTo(x+i*(s-q),y+j*s)}ctx.stroke()}
function overlay(b,what){
  const W=over.width,H=over.height,k=W/390;ctx.clearRect(0,0,W,H);grid(ctx,W,H,1.5*k);
  if(!pose)return;const u=W/3,ok=what==='ok';
  outline(ctx,pose,W,H,ok?'#ffd964':'#ffffff',3*k);
  const[tx,ty]=[pose.eye[0]*u,pose.eye[1]*u];
  if(b&&!ok){ctx.setLineDash([6*k,6*k]);ctx.strokeStyle='#63c1f7';ctx.lineWidth=2.5*k;ctx.beginPath();ctx.moveTo(b.eye[0]*u,b.eye[1]*u);ctx.lineTo(tx,ty);ctx.stroke();ctx.setLineDash([]);
    ctx.fillStyle='#63c1f7';ctx.beginPath();ctx.arc(b.eye[0]*u,b.eye[1]*u,7*k,0,7);ctx.fill()}
  ctx.fillStyle=ok?'#ffd964':'#ff6a4d';ctx.beginPath();ctx.arc(tx,ty,11*k,0,7);ctx.fill();
  if(b){const r=Math.hypot(b.eye[0]-(b.s[0][0]+b.s[1][0])/2,b.eye[1]-b.s[0][1])*u;bracket(performance.now()-tapAt<2500?focusPt:[b.eye[0],b.eye[1]+.02],Math.max(18*k,r*.62),k,'#ffd964');
    let named=false;for(const l of lines)if(l.seen){const[x1,y1]=l.from,[x2,y2]=l.to;ctx.strokeStyle='#63c1f7';ctx.lineWidth=4*k;ctx.lineCap=ctx.lineJoin='round';const a=Math.atan2(y2-y1,x2-x1),e=[x2*u,y2*u];
      ctx.beginPath();ctx.moveTo(x1*u,y1*u);ctx.lineTo(...e);for(const d of[2.6,-2.6]){ctx.moveTo(...e);ctx.lineTo(e[0]+Math.cos(a+d)*15*k,e[1]+Math.sin(a+d)*15*k)}ctx.stroke();
      if(!named){label(ctx,t('t4'),(x1+x2)/2*u,(y1+y2)/2*u,k);named=true}}}
  if(pose.eye[0]!==1.5&&(!b||ok||what==='near'||what==='far'))label(ctx,t('space'),(pose.eye[0]<1.5?2.45:.55)*u,H*.36,k);
  // The arrow shows which way to turn the camera, or which way to move in a selfie.
  const front=pref.face==='user',a={left:Math.PI,right:0,up:-Math.PI/2,down:Math.PI/2,raise:-Math.PI/2,lower:Math.PI/2}[what];
  if(tilt?.roll!=null){const bad=/^roll/.test(what),w=(bad?95:42)*k,y=H*(bad?.52:.955);ctx.save();ctx.translate(W/2,y);ctx.lineCap='round';ctx.lineWidth=(bad?5:3)*k;
    ctx.strokeStyle='#ffffff90';ctx.beginPath();ctx.moveTo(-w,0);ctx.lineTo(w,0);ctx.stroke();ctx.rotate(tilt.roll*Math.PI/180);ctx.strokeStyle=Math.abs(tilt.roll)<3?'#ffd964':'#63c1f7';ctx.beginPath();ctx.moveTo(-w,0);ctx.lineTo(w,0);ctx.stroke();ctx.restore()}
  if(a!==undefined){const pt=front&&(what==='left'||what==='right')?a+Math.PI:a;arrow(ctx,Math.abs(Math.cos(pt))>.5?W/2+Math.cos(pt)*W*.36:W*(pose.eye[0]<1.5?.84:.16),H*.52,pt,80*k,'#63c1f7')}
}
function hero(){const c=$('hero'),r=c.getBoundingClientRect(),d=Math.min(devicePixelRatio||1,2);if(!r.width)return;c.width=r.width*d;c.height=r.height*d;
  const g=c.getContext('2d'),W=c.width,H=c.height;g.fillStyle='#8d3424';g.fillRect(0,0,W,H);
  const fh=H*1.02,fw=fh*.75,x0=(W-fw)/2,seat=H*.7;
  g.fillStyle='#d9693f';g.beginPath();g.moveTo(0,H*.1);g.lineTo(W*.8,H*.1);g.lineTo(W*.9,H);g.lineTo(0,H);g.fill(); // sunlight
  g.strokeStyle='#6f261955';g.lineWidth=d;const tw=26*d;g.beginPath();for(let x=0;x<W;x+=tw){g.moveTo(x,0);g.lineTo(x,seat)}for(let y=0;y<seat;y+=tw*2.6){g.moveTo(0,y);g.lineTo(W,y)}g.stroke();
  g.fillStyle='#5b1f1544';g.fillRect(0,seat+H*.1,W,H);g.fillStyle='#f08a55';g.fillRect(0,seat,W*.86,H*.1);g.fillStyle='#7a2c1d';g.fillRect(W*.86,seat,W,H*.1);
  // seated figure
  const p=POSES[2],u=fw/3,q=a=>[x0+a[0]*u,a[1]*u],L=(pts,w,col)=>{g.strokeStyle=col;g.lineWidth=w*u;g.lineCap=g.lineJoin='round';g.beginPath();pts.forEach(a=>g.lineTo(...q(a)));g.stroke()};
  g.save();g.translate(u*.38,u*.12);g.globalAlpha=.4;L([[1,1.4],[1,2.6]],.85,'#4a170f');g.restore();
  L([[1,1.25],[1,1.95]],.72,'#3a1a14'); // hair
  L([p.h[1],p.k[1],p.a[1]],.36,'#3f6f9e');L([p.h[0],p.k[0],p.a[0]],.36,'#4f86b8');L([[.95,3.85],[.78,3.95]],.22,'#fff3e6');
  g.fillStyle=g.strokeStyle='#ff9db0';g.lineWidth=.2*u;g.beginPath();[p.s[0],p.s[1],p.h[1],p.h[0]].forEach(a=>g.lineTo(...q(a)));g.closePath();g.stroke();g.fill();
  L([[1,1.5],[1,1.85]],.2,'#e8a884');
  for(const i of[0,1])L([p.s[i],p.e[i],p.w[i]],.17,i?'#e8a884':'#f6bd9b');
  g.fillStyle='#f6bd9b';g.beginPath();g.ellipse(...q([.97,1.36]),.25*u,.33*u,.08,0,7);g.fill();
  g.fillStyle='#3a1a14';g.beginPath();g.ellipse(...q([1,1.13]),.32*u,.19*u,0,0,7);g.fill();
  g.fillStyle='#fff';g.beginPath();g.roundRect(...q([1,3.02]),.2*u,.34*u,.04*u);g.fill();g.fillStyle='#ffd964';g.fillRect(...q([1,3.12]),.2*u,.12*u);
  // guide
  g.save();g.translate(x0,0);g.beginPath();g.rect(0,0,fw,fh);g.clip();grid(g,fw,fh,2*d);g.restore();g.strokeStyle='#fff';g.lineWidth=2*d;g.strokeRect(x0,0,fw,fh);
  g.fillStyle='#ff6a4d';g.beginPath();g.arc(...q([1,1.333]),.11*u,0,7);g.fill();
  arrow(g,...q([2.45,2.62]),Math.PI+.1,.62*u,'#63c1f7');arrow(g,...q([.32,2.55]),.1,.4*u,'#63c1f7')}

/* ---------- AI model, kept on this device ---------- */
let loading=null;
function progress(p){$('prog').value=p}
async function bytes(url,part,base){const r=await fetch(url);if(!r.ok)throw Error(url+' '+r.status);const total={'lib/pose.json':7703727,'lib/engine.wasm':9574032}[url];
  if(!r.body){return new Uint8Array(await r.arrayBuffer())}
  const rd=r.body.getReader(),out=[];let n=0;for(;;){const{done,value}=await rd.read();if(done)break;out.push(value);n+=value.length;progress(base+Math.min(1,n/total)*part)}
  const a=new Uint8Array(n);let o=0;for(const c of out){a.set(c,o);o+=c.length}return a}
function loadAI(){return loading??=(async()=>{
  const{PoseLandmarker}=await import('./lib/vision.js');
  const model=Uint8Array.from(atob(JSON.parse(new TextDecoder().decode(await bytes('lib/pose.json',38,0))).data),c=>c.charCodeAt(0));await bytes('lib/engine.wasm',60,38); // second read comes from the browser cache
  const make=delegate=>PoseLandmarker.createFromOptions({wasmLoaderPath:'lib/engine.js',wasmBinaryPath:'lib/engine.wasm'},{baseOptions:{modelAssetBuffer:model.slice(),delegate},runningMode:aiMode='VIDEO',numPoses:1});
  try{ai=await make('GPU')}catch{ai=await make('CPU')}
  loadAI.cpu=async()=>{try{ai.close()}catch{}ai=await make('CPU')};progress(100);return ai})().catch(e=>{console.error(e);loading=null;aiFail=true;return null})}
async function busy(text,job){$('busytext').textContent=text;$('busy').hidden=false;try{return await job()}finally{$('busy').hidden=true}}

/* ---------- camera ---------- */
const show=v=>{for(const i of['start','cam','done'])$(i).hidden=i!==v;if(v==='start')hero()};
function stop(){running=false;stream?.getTracks().forEach(x=>x.stop());stream=null;video.srcObject=null;hold=0;$('count').textContent='';try{speechSynthesis.cancel()}catch{}}
// Phone tilt sensor; stays null where the browser or the viewer does not give it.
let tilt=null,tiltAt=0,perms=null;
window.claude?.use?.('permissions').then(p=>{perms=p}).catch(()=>{});
addEventListener('deviceorientation',e=>{if(e.beta==null||e.gamma==null)return;const a=attitude(e.beta,e.gamma,pref.face==='user'),now=performance.now();
  if(!tilt||now-tiltAt>1000)tilt=a;else{tilt.pitch+=(a.pitch-tilt.pitch)*.25;tilt.roll=a.roll==null||tilt.roll==null?a.roll:tilt.roll+(a.roll-tilt.roll)*.25}tiltAt=now});
async function askSensors(){
  try{if(typeof DeviceOrientationEvent!=='undefined'&&DeviceOrientationEvent.requestPermission)await DeviceOrientationEvent.requestPermission()}catch{}
  if(!perms||askSensors.done)return;askSensors.done=true;
  try{sessionStorage.setItem('posecam-ask',Date.now())}catch{} // allowing may reload the page
  try{await Promise.race([perms.request(['camera','motion']),new Promise(r=>setTimeout(r,20000))])}catch{}
  try{sessionStorage.removeItem('posecam-ask')}catch{}}
async function start(){
  stop();await askSensors();
  if(!navigator.mediaDevices?.getUserMedia){fail('denied');return}
  try{stream=await navigator.mediaDevices.getUserMedia({audio:false,video:{facingMode:{ideal:pref.face},width:{ideal:2560},height:{ideal:1920}}})}
  catch(e){fail(e.name==='NotFoundError'||e.name==='OverconstrainedError'?'nocam':'denied');return}
  video.srcObject=stream;video.classList.toggle('mirror',pref.face==='user');fail('');show('cam');await video.play().catch(()=>{});
  resetPose();size();if(!ai&&!aiFail)await busy(t('load'),loadAI);
  if(!stream)return;running=true;last=0;requestAnimationFrame(loop)}
function fail(k){problem=k;$('problem').hidden=!k;$('problem').textContent=k?t(k==='denied'&&!window.claude?'blocked':k):'';if(k)show('start')}
function size(){const r=$('frame').getBoundingClientRect(),d=Math.min(devicePixelRatio||1,2);over.width=Math.round(r.width*d);over.height=Math.round(r.height*d);overlay(null,'')}
const small=document.createElement('canvas');small.width=288;small.height=384;const sg=small.getContext('2d',{willReadFrequently:true});
function box(w,h){const cw=Math.min(w,h*.75),ch=cw/.75;return[(w-cw)/2,(h-ch)/2,cw,ch]}
let last=0,gapMs=80,hold=0,aligned=0,anchor=null,state='',wasOk=false,lost=0,smooth=null,shown='',shownAt=0,errors=0;
function light(b){const u=96,s=Math.max(14,Math.hypot(b.eye[0]-(b.s[0][0]+b.s[1][0])/2,b.eye[1]-b.s[0][1])*u*.5);
  let ex=b.eye[0]*u;if(pref.face==='user'&&running)ex=288-ex;
  const x=Math.max(0,Math.min(287,ex-s/2|0)),y=Math.max(0,Math.min(383,b.eye[1]*u-s*.3|0)),d=sg.getImageData(x,y,Math.min(288-x,s|0)||1,Math.min(384-y,s|0)||1).data;
  return mean(d)}
function mean(d){let n=0;for(let i=0;i<d.length;i+=4)n+=.2126*d[i]+.7152*d[i+1]+.0722*d[i+2];return n/(d.length/4)/255}
function loop(now){if(!running)return;requestAnimationFrame(loop);
  if(now-last<gapMs||video.readyState<2||!video.videoWidth)return;last=now;
  sg.drawImage(video,...box(video.videoWidth,video.videoHeight),0,0,288,384);
  if(!ai){say('failai','');overlay(null,'');return}
  const t0=performance.now();let res;
  try{res=ai.detectForVideo(small,now);errors=0}catch(e){if(++errors===2){running=false;loadAI.cpu().then(()=>{running=true;requestAnimationFrame(loop)}).catch(()=>{ai=null;aiFail=true;running=true;requestAnimationFrame(loop)})}return}
  gapMs=Math.max(70,Math.min(400,(performance.now()-t0)*1.8));
  const lm=res.landmarks?.[0],b=lm&&body(lm,pref.face==='user');step(b&&b.seen?b:null,now)}
let rolled=false,highBad=false,highFor=0,highSkip=false,poseGood=0,poseBad='',shooting=false,stepAt=0;
// Phone angle: level first, then height. '' when fine or when there is no sensor.
function angle(b,now,framed){if(!tilt||now-tiltAt>1500){tilt=null;return''}
  if(tilt.roll!=null){rolled=Math.abs(tilt.roll)>(rolled?2.5:5);if(rolled)return tilt.roll<0?'rollL':'rollR'}
  if(!framed||pref.face==='user'||highSkip)return'';
  const[want,tol]=HEIGHT[pose.id],d=rise(b,tilt.pitch)-want;highBad=Math.abs(d)>tol*(highBad?.6:1);
  if(!highBad)return'';highFor+=Math.min(500,now-stepAt);if(highFor>9000)highSkip=true; // the estimate can be wrong: do not insist
  return d>0?'raise':'lower'}
function step(b,now){
  if(!b){lost++;if(lost>4){smooth=null;hold=aligned=0;wasOk=false;$('count').textContent='';if(lost>25)autoPose=null;lines=[];say('noone','c_'+pose.id);overlay(null,'')}return}
  lost=0;if(pref.pose==='auto'&&!autoPose){autoPose=pick(b,POSES,flipPose);setPose()}
  const c=compare(b,pose);if(smooth&&smooth.id===pose){for(const k of['dx','dy','zoom','pose'])smooth[k]+=(c[k]-smooth[k])*.45}else smooth={...c,id:pose};
  let what=order(smooth,wasOk?1.4:1);const framed=what==='ok',ang=angle(b,now,framed);stepAt=now;if(ang)what=ang;wasOk=framed&&!ang;state=what;
  findLines(b,now);if(now-tapAt>2500)focusOn(b.eye,now);
  const face=light(b),lit=face<.24?'dark':face>.93?'hot':'';
  if(!wasOk){hold=aligned=0;if(framed)wasOk=true;poseGood=0;anchor=null;$('count').textContent='';say(what,lit||'c_'+pose.id);overlay(b,what);return}
  if(!aligned){aligned=now;try{navigator.vibrate?.(30)}catch{}}
  if(anchor&&Math.hypot(anchor[0]-b.eye[0],anchor[1]-b.eye[1])>.13){anchor=null;hold=0;$('count').textContent=''}
  anchor??=b.eye;
  // The app only shoots by itself when the person is in the chosen pose; the button always works.
  const miss=check(b,pose);if(miss){poseBad=miss;poseGood=Math.max(-2,poseGood-1)}else poseGood=Math.min(4,poseGood+1);
  const ready=poseGood>=2;
  // In "choose for me", change to a pose the person is already doing instead of insisting.
  if(!ready&&pref.pose==='auto'&&now-aligned>3000){const fits=POSES.filter(p=>!check(b,p));if(fits.length){autoPose=pick(b,fits,flipPose);flipped=false;setPose();return}}
  if(!ready){hold=0;$('count').textContent='';say(pref.auto&&now-aligned<7000?'fix':'fixpress','pose');overlay(b,'pose');return}
  say(pref.auto?'still':'press',lit);
  if(pref.auto&&ready){hold||=now;const left=1800-(now-hold);$('count').textContent=left>0?Math.ceil(left/600):'';if(left<=0){overlay(b,what);take(true);return}}
  overlay(b,what)}
function say(k,h){const front=pref.face==='user',key=front&&TEXT.th['f'+k]?'f'+k:k,now=performance.now();
  if(key!==shown&&(now-shownAt>450||key==='still'||key==='press'||key==='snap')){shown=key;shownAt=now;$('order').textContent=t(key);speak(t(key))}
  const text=h==='pose'?t('tell')+t(poseBad):h?t(h):'';$('hint').hidden=!text;if($('hint').textContent!==text)$('hint').textContent=text}
let voiceOn=false,spoke=0;
const voiceFor=()=>{try{return speechSynthesis.getVoices().find(v=>v.lang.replace('_','-').startsWith(pref.lang))}catch{}};
function voices(){const v=voiceFor();$('voice').hidden=!v;if(!v)voiceOn=false;$('voice').setAttribute('aria-pressed',voiceOn)}
function speak(s){if(!voiceOn||performance.now()-spoke<1500)return;const v=voiceFor();if(!v)return;spoke=performance.now();speechSynthesis.cancel();const u=new SpeechSynthesisUtterance(s);u.voice=v;u.lang=v.lang;speechSynthesis.speak(u)}
try{speechSynthesis.addEventListener('voiceschanged',voices)}catch{}

/* ---------- photo ---------- */
function toneFor(m){return m>.03&&m<.34?Math.max(.7,Math.log(.4)/Math.log(m)):m>.85?1.2:1}
const grey=(c,w,h)=>{const d=c.getImageData(0,0,w,h).data,o=new Float32Array(w*h);for(let i=0;i<o.length;i++)o[i]=.3*d[i*4]+.59*d[i*4+1]+.11*d[i*4+2];return o};
const canvas=(w,h)=>{const c=document.createElement('canvas');c.width=Math.max(1,Math.round(w));c.height=Math.max(1,Math.round(h));return c};
const shrink=(src,x,y,sw,sh,w,h)=>{const g=canvas(w,h).getContext('2d',{willReadFrequently:true});g.imageSmoothingQuality='high';g.drawImage(src,x,y,sw,sh,0,0,g.canvas.width,g.canvas.height);return g};
// Real still photo from the camera sensor (Chrome on Android). Null where there is none.
async function sensorPhoto(){const tr=stream?.getVideoTracks()[0];if(!tr||!window.ImageCapture)return null;
  const wait=(p,ms)=>Promise.race([p,new Promise((_,n)=>setTimeout(()=>n(Error('slow')),ms))]);
  try{const ic=new ImageCapture(tr);let opt;
    try{const c=await wait(ic.getPhotoCapabilities(),1500),w=c.imageWidth?.max,h=c.imageHeight?.max;if(w&&h){const k=Math.min(1,Math.sqrt(12.6e6/(w*h)));opt={imageWidth:Math.round(w*k),imageHeight:Math.round(h*k)}}}catch{}
    let b;try{b=await wait(ic.takePhoto(opt),5000)}catch(e){if(!opt||e.message==='slow')throw e;b=await wait(ic.takePhoto(),4000)}
    return await createImageBitmap(b,{imageOrientation:'from-image'})}catch(e){console.warn('still photo',e);return null}}
// The still can cover a wider view than the video, so find the framed part in it.
function matchPhoto(ph,frame){
  const k=Math.min(1,480/Math.max(ph.width,ph.height)),base=shrink(ph,0,0,ph.width,ph.height,ph.width*k,ph.height*k).canvas,mw=Math.min(base.width,base.height*.75);
  const scan=(tw,fs,near)=>{const th=Math.round(tw/.75),T=grey(shrink(frame,0,0,frame.width,frame.height,tw,th),tw,th);let best={s:-1};
    for(const f of fs){const z=tw/(mw*f),W=Math.round(base.width*z),H=Math.round(base.height*z);if(W<tw||H<th)continue;const g=grey(shrink(base,0,0,base.width,base.height,W,H),W,H);
      const r=near?find(g,W,H,T,tw,th,Math.floor(near.x*W)-2,Math.ceil(near.x*W)+2,Math.floor(near.y*H)-2,Math.ceil(near.y*H)+2):find(g,W,H,T,tw,th);
      if(r.s>best.s)best={s:r.s,f,x:r.x/W,y:r.y/H}}return best};
  const a=scan(30,Array.from({length:13},(_,i)=>1-i*.045));if(a.s<.7)return null;
  const b=scan(90,[-.03,-.02,-.01,0,.01,.02,.03].map(d=>a.f+d).filter(f=>f<=1.0001),a);if(b.s<.8)return null;
  const w=mw*b.f/k;return{x:Math.max(0,Math.min(ph.width-w,b.x*ph.width)),y:Math.max(0,Math.min(ph.height-w/.75,b.y*ph.height)),w,h:w/.75,s:b.s}}
async function take(auto){
  if(!video.videoWidth||shooting)return;shooting=true;running=false;$('count').textContent='';const good=auto||(wasOk&&poseGood>=2),mine=stream;
  try{const[x,y,w,h]=box(video.videoWidth,video.videoHeight),front=pref.face==='user';
    const frame=canvas(w,h);frame.getContext('2d').drawImage(video,x,y,w,h,0,0,frame.width,frame.height);sg.drawImage(frame,0,0,288,384);
    let f=null;if(ai&&lost===0)try{const r=ai.detectForVideo(small,performance.now()).landmarks?.[0];if(r){running=true;f=light(body(r,front));running=false}}catch{running=false}
    if(!matchMedia('(prefers-reduced-motion:reduce)').matches)$('flash').animate([{opacity:.9},{opacity:0}],250);
    say('snap','');overlay(null,'');const ph=await sensorPhoto();if(stream!==mine)return; // closed while waiting
    let src=frame,r={x:0,y:0,w:frame.width,h:frame.height};if(ph&&ph.width*ph.height>w*h){const m=matchPhoto(ph,frame);if(m&&m.w>w){src=ph;r=m}}
    raw=canvas(r.w,r.h);const g=raw.getContext('2d');if(front){g.translate(raw.width,0);g.scale(-1,1)}g.drawImage(src,r.x,r.y,r.w,r.h,0,0,raw.width,raw.height);ph?.close();
    gamma=toneFor(f??mean(sg.getImageData(0,0,288,384).data));reason=[good?'r1':'r0'];if(gamma!==1)reason.push('r2');
    stop();from='cam';finish()}
  finally{shooting=false}}
let from='cam';
const mul=(a,b)=>a.map((r,i)=>i>2?r:[0,1,2,3].map(j=>r[0]*b[0][j]+r[1]*b[1][j]+r[2]*b[2][j]+(j===3?r[3]:0)));
function matrix(n,v){const I=(a,o=0)=>[[a,0,0,o],[0,a,0,o],[0,0,a,o]];
  if(n==='brightness')return I(v);if(n==='contrast')return I(v,(1-v)*127.5);
  if(n==='saturate')return[[.213+.787*v,.715-.715*v,.072-.072*v,0],[.213-.213*v,.715+.285*v,.072-.072*v,0],[.213-.213*v,.715-.715*v,.072+.928*v,0]];
  const k=1-v;return[[.393+.607*k,.769-.769*k,.189-.189*k,0],[.349-.349*k,.686+.314*k,.168-.168*k,0],[.272-.272*k,.534-.534*k,.131+.869*k,0]]}
function develop(src,style,gam){const c=document.createElement('canvas');c.width=src.width;c.height=src.height;const g=c.getContext('2d');g.drawImage(src,0,0);
  let M=[[1,0,0,0],[0,1,0,0],[0,0,1,0]];for(const[n,v]of style.f)M=mul(matrix(n,v),M);
  const lut=new Float32Array(256);for(let i=0;i<256;i++)lut[i]=255*Math.pow(i/255,gam);const[A,B,C]=M;
  for(let y=0;y<c.height;y+=256){const h=Math.min(256,c.height-y),im=g.getImageData(0,y,c.width,h),d=im.data;
    for(let i=0;i<d.length;i+=4){const r=lut[d[i]],q=lut[d[i+1]],b=lut[d[i+2]];d[i]=A[0]*r+A[1]*q+A[2]*b+A[3];d[i+1]=B[0]*r+B[1]*q+B[2]*b+B[3];d[i+2]=C[0]*r+C[1]*q+C[2]*b+C[3]}g.putImageData(im,0,y)}
  return c}
const toBlob=c=>new Promise(r=>c.toBlob(r,'image/jpeg',.93));let blob=null,before='',job=0;
const goodText=()=>[...reason.map(t),raw?`${raw.width}×${raw.height}`:''].filter(Boolean).join(' · ');
async function finish(){show('done');const me=++job;blob=null;$('save').disabled=true;$('good').textContent=goodText();$('savemsg').textContent=t('hold');
  await new Promise(r=>setTimeout(r,20));
  const style=STYLES.find(s=>s.id===pref.style),kk=1080/raw.width;
  if(kk<.8){const q=await toBlob(develop(shrink(raw,0,0,raw.width,raw.height,1080,raw.height*kk).canvas,style,gamma));if(me!==job)return;const u=URL.createObjectURL(q);$('shot').src=u;setTimeout(()=>URL.revokeObjectURL(u),20000);await new Promise(r=>setTimeout(r,30))}
  const b0=await toBlob(raw),b=await toBlob(develop(raw,style,gamma));if(me!==job)return;$('save').disabled=false;
  URL.revokeObjectURL(before);URL.revokeObjectURL(shotUrl);blob=b;before=URL.createObjectURL(b0);shotUrl=URL.createObjectURL(b);$('shot').src=shotUrl}
async function fromFile(file){
  let im;try{im=await createImageBitmap(file,{imageOrientation:'from-image'})}catch{fail('badfile');return}
  fail('');await busy(t('work'),async()=>{
    if(!ai&&!aiFail)await loadAI();const k=Math.min(1,3000/Math.max(im.width,im.height)),W=Math.round(im.width*k),H=Math.round(im.height*k);
    const c=document.createElement('canvas');c.width=W;c.height=H;c.getContext('2d').drawImage(im,0,0,W,H);let lm=null;
    if(ai)try{const s=document.createElement('canvas'),q=640/Math.max(W,H);s.width=W*q;s.height=H*q;s.getContext('2d').drawImage(c,0,0,s.width,s.height);
      await ai.setOptions({runningMode:'IMAGE'});lm=ai.detect(s).landmarks?.[0];await ai.setOptions({runningMode:'VIDEO'})}catch(e){console.error(e)}
    if(lm&&Math.min(lm[11].visibility??1,lm[12].visibility??1)<.4)lm=null;
    if(lm){const r=crop(W,H,lm);raw=document.createElement('canvas');raw.width=Math.round(r.w);raw.height=Math.round(r.h);raw.getContext('2d').drawImage(c,r.x,r.y,r.w,r.h,0,0,raw.width,raw.height);
      sg.drawImage(raw,0,0,288,384);const m=lm.map(p=>({...p,x:(p.x*W-r.x)/r.w,y:(p.y*H-r.y)/r.h}));gamma=toneFor(light(body(m,false)));reason=['r3']}
    else{raw=c;sg.drawImage(c,0,0,288,384);gamma=toneFor(mean(sg.getImageData(0,0,288,384).data));reason=['r4']}
    if(gamma!==1&&reason[0]!=='r4')reason.push('r2')});
  from='file';finish()}

/* ---------- controls ---------- */
function setPose(){const p=pref.pose==='auto'?(autoPose??POSES[0]):POSES.find(x=>x.id===pref.pose);pose=flipped?flipPose(p):p;smooth=null;hold=aligned=0;wasOk=false;$('count').textContent=''}
function resetPose(){highSkip=highBad=false;highFor=poseGood=0;lines=[];focusPt=null;focusAt=-1e9;autoPose=null;flipped=false;lost=0;shown='';setPose()}
function thumbs(){const box=$('poses');box.replaceChildren();for(const p of[{id:'auto'},...POSES]){const b=document.createElement('button');b.setAttribute('aria-pressed',pref.pose===p.id);
    if(p.eye){const c=document.createElement('canvas');c.width=72;c.height=96;const g=c.getContext('2d');g.fillStyle=g.strokeStyle='#fff6ef';limbs(g,p,24,0);b.append(c)}
    else b.style.paddingLeft='12px';
    b.append(t('p_'+p.id));b.onclick=()=>{pref.pose=p.id;keep();resetPose();thumbs();overlay(null,'')};box.append(b)}}
function chips(){for(const id of['styles','styles2']){const box=$(id);box.replaceChildren();for(const s of STYLES){const b=document.createElement('button');b.textContent=t('s_'+s.id);b.setAttribute('aria-pressed',pref.style===s.id);
    b.onclick=()=>{pref.style=s.id;keep();chips();if(!$('done').hidden)finish()};box.append(b)}}
  video.style.filter=STYLES.find(s=>s.id===pref.style).f.map(([n,v])=>`${n}(${v})`).join(' ')||'none'}
const fig=(x,y)=>`<circle cx="${x}" cy="${y}" r="9" fill="#3a1a14"/><path d="M${x-13} ${y+44}v-20q0-12 13-12t13 12v20z" fill="#ff9db0"/>`,rule='<path d="M40 0v90M80 0v90M0 30h120M0 60h120" stroke="#fff" stroke-opacity=".7"/>';
const TIPS=[`<rect width="120" height="90" fill="#c2553a"/>${fig(40,34)}${rule}<circle cx="40" cy="30" r="5" fill="#ff6a4d" stroke="#fff"/>`,
 `<rect width="120" height="90" fill="#63c1f7"/><path d="M0 74h120v16H0z" fill="#f2e2cf"/>${fig(86,40)}<path d="M66 40H22m9-8-9 8 9 8" stroke="#fff" stroke-width="4" fill="none" stroke-linecap="round"/>`,
 `<rect width="120" height="90" fill="#8d3424"/><path d="M0 0h50l46 90H0z" fill="#f08a55"/><circle cx="16" cy="16" r="9" fill="#ffd964"/>${fig(58,40)}`,
 `<rect width="120" height="90" fill="#63c1f7"/><path d="M0 44h120v46H0z" fill="#9c4a34"/><path d="M8 90 56 44h10l46 46z" fill="#f2e2cf"/><path d="M60 88v-8m0-6v-6" stroke="#9c4a34" stroke-width="3"/><g transform="translate(30.500 14) scale(.5)">${fig(60,28)}</g>`];
function words(){document.documentElement.lang=pref.lang;document.querySelectorAll('[data-t]').forEach(e=>e.textContent=t(e.dataset.t));for(const i of['lang1','lang2'])$(i).textContent=pref.lang==='th'?'ລາວ':'ไทย';
  $('auto').textContent=t(pref.auto?'autoOn':'autoOff');$('auto').setAttribute('aria-pressed',pref.auto);$('tiplist').innerHTML=TIPS.map((s,i)=>`<div><svg viewBox="0 0 120 90" aria-hidden="true">${s}</svg><b>${t('t'+(i+1))}</b><span>${t('t'+(i+1)+'b')}</span></div>`).join('');
  if(problem)fail(problem);if(!$('done').hidden)$('good').textContent=goodText();shown='';thumbs();chips();voices()}
for(const i of['lang1','lang2'])$(i).onclick=()=>{pref.lang=pref.lang==='th'?'lo':'th';keep();words()};
for(const i of['tips1','tips2'])$(i).onclick=()=>$('tipbox').showModal();$('tipclose').onclick=()=>$('tipbox').close();
$('open').onclick=start;$('back').onclick=()=>{stop();show('start')};
$('auto').onclick=()=>{pref.auto=!pref.auto;keep();hold=0;$('count').textContent='';words()};
$('flip').onclick=()=>{flipped=!flipped;setPose();overlay(null,'')};
$('swap').onclick=()=>{pref.face=pref.face==='user'?'environment':'user';keep();start()};
$('voice').onclick=()=>{voiceOn=!voiceOn;voices();if(voiceOn){spoke=0;speak($('order').textContent)}};
$('frame').onclick=e=>{const r=$('frame').getBoundingClientRect(),now=performance.now();focusAt=-1e9;const pt=[(e.clientX-r.left)/r.width*3,(e.clientY-r.top)/r.height*4];focusPt=null;focusOn(pt,now);focusPt=pt;tapAt=now};
$('shutter').onclick=()=>take(false);
$('file').onchange=e=>{const f=e.target.files[0];e.target.value='';if(f)fromFile(f)};
$('again').onclick=()=>{job++;if(from==='cam')start();else show('start')};
let orig=false;$('compare').onpointerdown=()=>{if(before)$('shot').src=before};for(const e of['pointerup','pointerleave','pointercancel'])$('compare').addEventListener(e,()=>{if(shotUrl)$('shot').src=shotUrl});
$('compare').onkeydown=e=>{if(e.key===' '||e.key==='Enter'){orig=!orig;$('shot').src=orig?before:shotUrl;e.preventDefault()}};$('compare').oncontextmenu=e=>e.preventDefault();
$('save').onclick=async()=>{if(!blob)return;const d=new Date(),n=x=>String(x).padStart(2,'0');try{await downloads.save({filename:`photo-${d.getFullYear()}${n(d.getMonth()+1)}${n(d.getDate())}-${n(d.getHours())}${n(d.getMinutes())}${n(d.getSeconds())}.jpg`,data:blob});$('savemsg').textContent=t('saved')}catch(e){console.error(e);$('savemsg').textContent=t('nosave')}};
// On its own website (not inside claude.ai) the browser's own download and share are available.
const alone=!window.claude&&window.top===window;
if(alone){downloads={save:async({filename,data})=>{const f=new File([data],filename,{type:'image/jpeg'});
    if(/iPhone|iPad/.test(navigator.userAgent)&&navigator.canShare?.({files:[f]}))return navigator.share({files:[f]});
    const a=document.createElement('a');a.href=URL.createObjectURL(data);a.download=filename;document.body.append(a);a.click();a.remove();setTimeout(()=>URL.revokeObjectURL(a.href),60000)}};$('save').hidden=false;
  navigator.serviceWorker?.register('sw.js').catch(()=>{})}
window.claude?.use?.('downloads').then(d=>{downloads=d;$('save').hidden=!d}).catch(()=>{});
let resume=false;document.addEventListener('visibilitychange',()=>{if(document.hidden){resume=!!stream;if(stream)stop()}else if(resume&&!$('cam').hidden){resume=false;start()}});
new ResizeObserver(()=>{if(!$('cam').hidden)size();if(!$('start').hidden)hero()}).observe(document.body);
$('hero').addEventListener('contextmenu',e=>e.preventDefault());
try{const a=+sessionStorage.getItem('posecam-ask');sessionStorage.removeItem('posecam-ask');if(Date.now()-a<60000)fail('ready')}catch{}
setPose();words();hero();document.documentElement.dataset.ready='1';
