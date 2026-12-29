import{body,compare,order,pick,crop,leading,check,attitude,rise,HEIGHT,find,arrange,gaze,symmetry,doorway,triangle,slant,group,compareGroup,checkGroup,pickGroup,headShape,cropGroup,scene,aim,score,near1,head}from'./coach.js';
const $=i=>document.getElementById(i),video=$('video'),over=$('over'),ctx=over.getContext('2d');
let pref={lang:'th',auto:true,style:'natural',face:'environment',pose:'auto',comp:'auto',mode:'auto',view:'auto',pair:'auto',crowd:'auto'};
try{Object.assign(pref,JSON.parse(localStorage.getItem('posecam')||'{}'))}catch{}
if(!TEXT[pref.lang])pref.lang='th';{let old=null;try{old=localStorage.getItem('posecam')}catch{}const ask=new URLSearchParams(location.search).get('lang'),own=(navigator.language||'').slice(0,2);if(TEXT[ask])pref.lang=ask;else if(!old&&TEXT[own])pref.lang=own}if(!STYLES.some(s=>s.id===pref.style))pref.style='natural';if(pref.pose!=='auto'&&!POSES.some(p=>p.id===pref.pose))pref.pose='auto';
if(pref.comp!=='auto'&&!COMPS.includes(pref.comp))pref.comp='auto';
if(!['auto','view','people'].includes(pref.mode))pref.mode='auto';if(pref.view!=='auto'&&!VIEWS.includes(pref.view))pref.view='auto';for(const k of['pair','crowd'])if(pref[k]!=='auto'&&!GROUPS[k].includes(pref[k]))pref[k]='auto';
const keep=()=>{try{localStorage.setItem('posecam',JSON.stringify(pref))}catch{}};
const t=k=>TEXT[pref.lang][k]??k;
let stream=null,running=false,pose=null,flipped=false,autoPose=null,ai=null,aiMode='',aiFail=false,raw=null,gamma=1,shotUrl='',problem='',reason=[],downloads=null;

/* ---------- drawing ---------- */
const OK='#5fd698',GO='#6cb2ff'; // reached, and where to go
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
  c.fillStyle='#f4f6f7';c.beginPath();c.roundRect(x,y-h/2,w,h,h/2);c.fill();c.fillStyle='#15181b';c.textBaseline='middle';c.fillText(s,x+9*k,y+k)}
let lines=[],linesAt=0,focusAt=0,focusPt=null,tapAt=-1e9;
const lg=Object.assign(document.createElement('canvas'),{width:144,height:192}).getContext('2d',{willReadFrequently:true});
// What the scene and the body offer: mirror halves, a doorway, leading lines, a slant, a triangle.
const compNow=()=>comp;let comp='thirds',looks=0,votes={},sym=0,door=null,doorSeen=0,shape=null;
function found(){return{thirds:true,center:true,diagonal:!!slanted()||lines.some(l=>l.seen&&steep(l)),lines:lines.some(l=>l.seen),symm:sym>.55,frame:doorSeen>1,vsymm:sym>.55,vframe:doorSeen>1,vlines:lines.some(l=>l.seen),horizon:seenScene?.horizon!=null,object:!!seenScene?.thing,middle:!!seenScene?.thing,tri:shape?.length===3}[comp]??false}
const steep=l=>{const a=Math.atan2(Math.abs(l.to[1]-l.from[1]),Math.abs(l.to[0]-l.from[0]));return a>.3&&a<1.25};
const slanted=()=>shape?.length===2?shape:null;
const real=c=>({middle:'center',vlines:'lines',vsymm:'symm',vframe:'frame',vfore:'fore'})[c]??c;
function chooseComp(){const v=(k,n=3)=>(votes[k]||0)>=n;return v('frame')?'frame':v('symm')?'symm':v('lines',4)&&lines.some(l=>l.seen)?'lines':'thirds'}
function findLines(b,now,bs){const first=f=>{for(const x of bs??[b]){const r=f(x);if(r)return r}return null};
  if(b.vis||bs)shape=comp==='tri'?bs&&headShape(bs)||first(triangle):comp==='diagonal'?first(slant):null;if(now-linesAt<(looks<4?250:600))return;linesAt=now;looks++;lg.save();if(pref.face==='user'){lg.translate(144,0);lg.scale(-1,1)}lg.drawImage(small,0,0,144,192);lg.restore();
  const im=lg.getImageData(0,0,144,192).data,next=leading(im,b),d=doorway(im,b),s=symmetry(im,b);
  sym=looks<2?s:sym*.5+s*.5;doorSeen=d&&(!door||Math.abs(d.x0-door.x0)+Math.abs(d.x1-door.x1)<.4)?doorSeen+1:d?1:0;door=d;
  if(d?.y0!=null)votes.frame=(votes.frame||0)+1;if(s>.72)votes.symm=(votes.symm||0)+1;if(next.length)votes.lines=(votes.lines||0)+1;
  // Show a line only when two looks in a row agree, so that it does not jump about.
  for(const n of next){const o=lines.find(l=>l.side===n.side);n.seen=o&&Math.abs(o.from[1]-n.from[1])<.35&&Math.abs(o.to[1]-n.to[1])<.35?o.seen+1:0}lines=next}
// Ask the camera to focus and meter on the face (or the tapped point), where the phone allows it.
let cam={},ev=0,evAt=0,boost=1;
const track0=()=>{const tr=stream?.getVideoTracks()[0];return tr?.getCapabilities?tr:null};
function tune(tr,a){Object.assign(cam,a);if(Object.keys(cam).length)tr.applyConstraints({advanced:[{...cam}]}).catch(()=>{})}
function focusOn(pt,now){const tr=track0();if(!tr||now-focusAt<1500||focusPt&&Math.hypot(pt[0]-focusPt[0],pt[1]-focusPt[1])<.3)return;focusAt=now;focusPt=pt;
  try{const cap=tr.getCapabilities(),vw=video.videoWidth,vh=video.videoHeight,[x,y,w,h]=box(vw,vh),fx=pref.face==='user'?1-pt[0]/3:pt[0]/3,a={};
    if(tr.getSettings&&'pointsOfInterest'in(navigator.mediaDevices.getSupportedConstraints?.()??{}))a.pointsOfInterest=[{x:(x+fx*w)/vw,y:(y+pt[1]/4*h)/vh}];
    if(cap.focusMode?.includes('continuous'))a.focusMode='continuous';if(cap.exposureMode?.includes('continuous'))a.exposureMode='continuous';
    tune(tr,a)}catch{}}
// Automatic light: turn the camera's own exposure up or down until the face (or the view) is well lit.
// What the camera cannot do is shown by brightening the preview; the photo gets the same help in develop().
function expose(m,view,now){if(now-evAt<900||!(m>.01))return;evAt=now;const lo=view?.26:.38,hi=view?.72:.68,goal=m<lo?lo+.06:m>hi?hi-.06:m;let done=false;
  if(goal!==m)try{const tr=track0(),c=tr?.getCapabilities().exposureCompensation;if(c&&c.max>c.min){
    const d=sg.getImageData(0,0,288,384).data;let clip=0;for(let i=0;i<d.length;i+=64)if(d[i]>250&&d[i+1]>250&&d[i+2]>250)clip++;clip/=d.length/64;
    let next=ev+Math.max(-.7,Math.min(.7,2.2*Math.log2(goal/m)*.6));if(next>ev&&clip>.3)next=ev; // a bright window is already white
    const st=c.step||.1;next=Math.max(Math.max(c.min,-2),Math.min(Math.min(c.max,2),Math.round(next/st)*st));if(Math.abs(next-ev)>=st*.9){ev=next;done=true;tune(tr,{exposureCompensation:ev})}}}catch{}
  const want=!done&&m<lo?Math.min(1.35,Math.pow((lo+.04)/m,.6)):1;boost+=(want-boost)*.5;if(Math.abs(boost-1)<.03)boost=1;look()}
function look(){const f=STYLES.find(s=>s.id===pref.style).f.map(([n,v])=>`${n}(${v})`);if(boost!==1)f.unshift(`brightness(${boost.toFixed(2)})`);const s=f.join(' ')||'none';if(video.style.filter!==s)video.style.filter=s}

/* ---------- how good is it, and what should the person do ---------- */
let pct=0,pctAt=0,lastPct=0;
const PART={near:'size',far:'size',left:'place',right:'place',up:'place',down:'place',rollL:'level',rollR:'level',fix:'pose',fixpress:'pose',gfix:'pose',gfixpress:'pose',fixcomp:'comp',nothing:'place',nohorizon:'place'};
// parts: 0..1 for each side of the picture, null while nothing is seen. list: [text, true|false|null (cannot be seen)]
function rate(parts,list,slim){const c=$('card'),now=performance.now();c.hidden=!list;if(!list)return;
  if(!parts){pct=0;$('pctn').textContent='–';$('gain').textContent=''}
  else{const s=score(parts);pct=pct?pct+(s.v-pct)*.35:s.v;lastPct=Math.round(pct);
    if(now-pctAt>350){pctAt=now;$('pctn').textContent=lastPct+'%';const g=Math.round(s.lost[PART[shown.replace(/^f(?=near|far|left|right|up|down)/,'')]]??0);$('gain').textContent=g>=3?t('gain').replace('#',g):''}}
  $('pct').classList.toggle('high',!!parts&&pct>=80);$('pctw').textContent=t('pretty');c.classList.toggle('slim',!!slim);
  const next=list.findIndex(q=>q[1]===false),html=list.map(([x,ok],i)=>`<li class="${ok?'yes':i===next?'now':''}">${x}</li>`).join('');if(c.dataset.h!==html){c.dataset.h=html;$('steplist').innerHTML=html}}
const stepsOf=(id,a=[])=>t('st_'+id).split('|').map((x,i)=>[x,a[i]??null]);
// The three steps of a pose, ticked where the camera can see them.
function poseSteps(b){const l=stepsOf(pose.id);if(!b)return l;const miss=check(b,pose),legs=/^q_/.test(miss),h=head(b);
  if(['sit','stand','walk'].includes(pose.id)||legs)l[0][1]=!legs&&miss!=='m_walk';if(legs)l[0][0]=t(miss);
  if(['half','hair','stand'].includes(pose.id)&&!legs)l[1][1]=!miss;if(h)l[2]=[t('back'),false];return l}
function bracket(p,s,k,col){const u=over.width/3,x=p[0]*u,y=p[1]*u,q=s*.35;ctx.strokeStyle=col;ctx.lineWidth=2.5*k;ctx.lineCap='round';ctx.beginPath();for(const[i,j]of[[-1,-1],[1,-1],[1,1],[-1,1]]){ctx.moveTo(x+i*s,y+j*(s-q));ctx.lineTo(x+i*s,y+j*s);ctx.lineTo(x+i*(s-q),y+j*s)}ctx.stroke()}
// Lines of the chosen arrangement; what was really found is drawn in yellow.
function guide(k,u,W,H,b){const c=ctx,comp=real(compNow()),path=(pts,col,w,dash,close)=>{c.strokeStyle=col;c.lineWidth=w*k;c.lineCap=c.lineJoin='round';c.setLineDash(dash?[9*k,8*k]:[]);c.beginPath();for(const q of pts)c.lineTo(q[0]*u,q[1]*u);if(close)c.closePath();c.stroke();c.setLineDash([])};
  const soft='#ffffffb8',hit=OK,box=(x0,y0,x1,y1)=>[[x0,y0],[x1,y0],[x1,y1],[x0,y1]];
  if(['thirds','lines','fore','tri','horizon','object'].includes(comp))grid(c,W,H,1.5*k);
  if(comp==='thirds'){c.fillStyle='#ffffffb0';for(const x of[1,2])for(const y of[4/3,8/3]){c.beginPath();c.arc(x*u,y*u,6*k,0,7);c.fill()}}
  if(comp==='center'){path([[1.5,0],[1.5,4]],soft,1.5);path([[0,2],[3,2]],soft,1.5)}
  if(comp==='symm')path([[1.5,0],[1.5,4]],b&&sym>.55?hit:soft,3);
  if(comp==='diagonal'){const f=pose&&pose.k[1][0]<pose.k[0][0];path(f?[[0,0],[3,4]]:[[3,0],[0,4]],soft,2);if(b&&slanted())path(shape,hit,5)}
  if(comp==='frame'){if(b&&door&&doorSeen>1)path(box(door.x0,door.y0??.05,door.x1,3.95),hit,4,false,true);else path(box(.45,.35,2.55,3.95),soft,3,true,true)}
  if(comp==='tri'&&b&&shape?.length===3)path(shape,hit,4,false,true);
  if(comp==='fore'&&(pose||kind!=='solo')){const l=pose?pose.eye[0]>=1.5:true,x0=l?.06:2.04;path(box(x0,1.9,x0+.9,3.94),GO,3,true,true);label(c,t('near_cam'),(x0+.45)*u,2.12*u,k*.8)}}
function target(x,y,k,ok){ctx.beginPath();ctx.arc(x,y,9*k,0,7);ctx.fillStyle=ok?OK:'#fff';ctx.fill();ctx.strokeStyle='#15181b';ctx.lineWidth=2*k;ctx.stroke();ctx.beginPath();ctx.arc(x,y,14*k,0,7);ctx.strokeStyle=ok?OK:'#fff';ctx.stroke()}
function overlay(b,what){
  const W=over.width,H=over.height,k=W/390;ctx.clearRect(0,0,W,H);const u=W/3,ok=what==='ok';guide(k,u,W,H,b);
  if(!pose)return;
  outline(ctx,pose,W,H,ok?OK:'#ffffff',3*k);
  const[tx,ty]=[pose.eye[0]*u,pose.eye[1]*u];
  if(b&&!ok){ctx.setLineDash([6*k,6*k]);ctx.strokeStyle=GO;ctx.lineWidth=2.5*k;ctx.beginPath();ctx.moveTo(b.eye[0]*u,b.eye[1]*u);ctx.lineTo(tx,ty);ctx.stroke();ctx.setLineDash([]);
    ctx.fillStyle=GO;ctx.beginPath();ctx.arc(b.eye[0]*u,b.eye[1]*u,7*k,0,7);ctx.fill()}
  target(tx,ty,k,ok);
  if(b){const r=Math.hypot(b.eye[0]-(b.s[0][0]+b.s[1][0])/2,b.eye[1]-b.s[0][1])*u;bracket(performance.now()-tapAt<2500?focusPt:[b.eye[0],b.eye[1]+.02],Math.max(18*k,r*.62),k,OK);
    let named=false;if(comp==='lines'||comp==='diagonal')for(const l of lines)if(l.seen){const[x1,y1]=l.from,[x2,y2]=l.to;ctx.strokeStyle=GO;ctx.lineWidth=4*k;ctx.lineCap=ctx.lineJoin='round';const a=Math.atan2(y2-y1,x2-x1),e=[x2*u,y2*u];
      ctx.beginPath();ctx.moveTo(x1*u,y1*u);ctx.lineTo(...e);for(const d of[2.6,-2.6]){ctx.moveTo(...e);ctx.lineTo(e[0]+Math.cos(a+d)*15*k,e[1]+Math.sin(a+d)*15*k)}ctx.stroke();
      if(!named){label(ctx,t('k_lines'),(x1+x2)/2*u,(y1+y2)/2*u,k);named=true}}}
  if(pose.eye[0]!==1.5&&comp!=='fore'&&(!b||ok||what==='near'||what==='far'))label(ctx,t('space'),(pose.eye[0]<1.5?2.45:.55)*u,H*.36,k);
  tail(what,k,u,W,H,pose.eye[0]<1.5?.84:.16)}
function base(b){const W=over.width,H=over.height,k=W/390,u=W/3;ctx.clearRect(0,0,W,H);guide(k,u,W,H,b);return[W,H,k,u]}
const clear=()=>{if(kind==='solo')overlay(null,'');else base(null)};
function move(from,to,k,u,ok){if(!ok){ctx.setLineDash([6*k,6*k]);ctx.strokeStyle=GO;ctx.lineWidth=2.5*k;ctx.beginPath();ctx.moveTo(from[0]*u,from[1]*u);ctx.lineTo(to[0]*u,to[1]*u);ctx.stroke();ctx.setLineDash([]);ctx.fillStyle=GO;ctx.beginPath();ctx.arc(from[0]*u,from[1]*u,7*k,0,7);ctx.fill()}target(to[0]*u,to[1]*u,k,ok)}
function paths(k,u){if(!['lines','diagonal'].includes(real(comp)))return;for(const l of lines)if(l.seen){const a=Math.atan2(l.to[1]-l.from[1],l.to[0]-l.from[0]),e=[l.to[0]*u,l.to[1]*u];ctx.strokeStyle=OK;ctx.lineWidth=4*k;ctx.lineCap=ctx.lineJoin='round';ctx.beginPath();ctx.moveTo(l.from[0]*u,l.from[1]*u);ctx.lineTo(...e);for(const d of[2.6,-2.6]){ctx.moveTo(...e);ctx.lineTo(e[0]+Math.cos(a+d)*15*k,e[1]+Math.sin(a+d)*15*k)}ctx.stroke()}}
function overlayGroup(bs,g,what){const[W,H,k,u]=base(g),ok=what==='ok';paths(k,u);
  for(const b of bs){const r=Math.hypot(b.eye[0]-(b.s[0][0]+b.s[1][0])/2,b.eye[1]-b.s[0][1])*u;bracket([b.eye[0],b.eye[1]+.02],Math.max(14*k,r*.62),k,ok?OK:'#fff')}
  if(what!=='pose')move([g.eye[0],g.eye[1]],[1.5,g.eye[1]+(ok?0:smooth?.dy??0)],k,u,ok);
  tail(what,k,u,W,H,.84)}
function overlayView(s,a,what){const[W,H,k,u]=base(viewBody),ok=what==='ok';paths(k,u);
  const line=(y,col,w,dash)=>{ctx.strokeStyle=col;ctx.lineWidth=w*k;ctx.setLineDash(dash?[9*k,8*k]:[]);ctx.beginPath();ctx.moveTo(0,y*u);ctx.lineTo(W,y*u);ctx.stroke();ctx.setLineDash([])};
  if(comp==='horizon'&&s?.horizon!=null){if(a&&!ok)line(a.y,'#fff',3,true);line(s.horizon,ok?OK:GO,4)}
  if(s?.thing&&['horizon','object','middle'].includes(comp)){const q=s.thing;if(comp!=='horizon'||a?.x!=null){ctx.strokeStyle=ok?OK:'#fff';ctx.lineWidth=2.5*k;ctx.beginPath();ctx.roundRect((q.x-q.w/2)*u,(q.y-q.h/2)*u,q.w*u,q.h*u,10*k);ctx.stroke()}if(a&&comp!=='horizon')move([q.x,q.y],[a.x,a.y],k,u,ok)}
  tail(what,k,u,W,H,.84)}
function tail(what,k,u,W,H,side){
  // The arrow shows which way to turn the camera, or which way to move in a selfie.
  const front=pref.face==='user',a={left:Math.PI,right:0,up:-Math.PI/2,down:Math.PI/2,raise:-Math.PI/2,lower:Math.PI/2}[what];
  if(tilt?.roll!=null){const bad=/^roll/.test(what),w=(bad?95:42)*k,y=H*(bad?.52:.045);ctx.save();ctx.translate(W/2,y);ctx.lineCap='round';ctx.lineWidth=(bad?5:3)*k;
    ctx.strokeStyle='#ffffff90';ctx.beginPath();ctx.moveTo(-w,0);ctx.lineTo(w,0);ctx.stroke();ctx.rotate(tilt.roll*Math.PI/180);ctx.strokeStyle=Math.abs(tilt.roll)<3?OK:GO;ctx.beginPath();ctx.moveTo(-w,0);ctx.lineTo(w,0);ctx.stroke();ctx.restore()}
  if(a!==undefined){const pt=front&&(what==='left'||what==='right')?a+Math.PI:a;arrow(ctx,Math.abs(Math.cos(pt))>.5?W/2+Math.cos(pt)*W*.36:W*side,H*.52,pt,80*k,GO)}
}
// A lake at dusk with two people on the left third.
function hero(){const c=$('hero'),r=c.getBoundingClientRect(),d=Math.min(devicePixelRatio||1,2);if(!r.width)return;c.width=r.width*d;c.height=r.height*d;
  const g=c.getContext('2d'),W=c.width,H=c.height,fade=(y0,y1,...cs)=>{const q=g.createLinearGradient(0,y0,0,y1);cs.forEach((x,i)=>q.addColorStop(i/(cs.length-1),x));return q};
  const fh=Math.min(H*.94,W*.92/.75),fw=fh*.75,x0=(W-fw)/2,y0=(H-fh)/2,u=fw/3,P=(x,y)=>[x0+x*u,y0+y*u],hz=y0+u*8/3;
  g.fillStyle=fade(0,hz,'#34506a','#7f9fb6','#e6d2c2');g.fillRect(0,0,W,hz);
  g.fillStyle='#fff3e2';g.beginPath();g.arc(...P(2,4/3+.25),.2*u,0,7);g.fill();
  const ridge=(pts,col)=>{g.fillStyle=col;g.beginPath();g.moveTo(0,hz);let[px,py]=P(...pts[0]);g.lineTo(0,py);g.lineTo(px,py);for(const q of pts.slice(1)){const[x,y]=P(...q);g.quadraticCurveTo(px+(x-px)*.55,py+(y-py)*.25,x,y);px=x;py=y}g.lineTo(W,py);g.lineTo(W,hz);g.fill()};
  ridge([[-1.6,2.3],[-.5,1.75],[.3,2.15],[1.2,1.6],[2.1,2.2],[3,1.85],[4.4,2.3]],'#8ba3b3');ridge([[-1.6,2.1],[-.6,2.35],[.6,2.2],[1.5,2.5],[2.6,2.05],[3.3,2.3],[4.4,1.95]],'#5b788b');
  g.fillStyle=fade(hz,H,'#b9b6b4','#4f6c80','#223544');g.fillRect(0,hz,W,H-hz);
  g.strokeStyle='#f4e2d2';g.lineCap='round';for(const[y,w]of[[2.78,.34],[2.88,.2],[2.99,.28],[3.12,.13]]){g.lineWidth=.028*u;g.globalAlpha=.75;g.beginPath();g.moveTo(...P(2-w,y));g.lineTo(...P(2+w,y));g.stroke()}g.globalAlpha=1;
  g.fillStyle='#16232d';g.beginPath();g.moveTo(0,H);g.lineTo(0,y0+3.42*u);g.quadraticCurveTo(...P(1,3.32),...P(2.1,3.72));g.quadraticCurveTo(...P(2.6,3.9),...P(3.2,4.4));g.lineTo(x0+3.2*u,H);g.fill();
  const man=(px,py,s,top,leg,hair,long,dir)=>{const L=(pts,w,col)=>{g.strokeStyle=col;g.lineWidth=w*u*s;g.lineJoin='round';g.beginPath();pts.forEach(([x,y])=>g.lineTo(...P(px+x*s*dir,py+y*s)));g.stroke()},skin='#e2b394';
    L([[-.09,1.02],[-.1,1.5],[-.12,1.98]],.17,leg);L([[.09,1.02],[.13,1.5],[.12,1.98]],.17,leg);
    if(long)L([[0,.02],[-.05,.42]],.3,hair);L([[0,.2],[0,.36]],.12,skin);L([[-.1,.48],[.1,.48],[.08,.98],[-.08,.98],[-.1,.48]],.2,top);
    L([[-.18,.48],[-.25,.8],[-.2,1.08]],.11,top);L([[.18,.48],[.32,.74],[.46,.62]],.11,top);
    g.fillStyle=skin;g.beginPath();g.ellipse(...P(px+.02*s*dir,py+.05*s),.125*u*s,.165*u*s,0,0,7);g.fill();L([[-.07,-.07],[.05,-.1]],.16,hair)};
  man(.78,1.62,.93,'#2f4757','#1d2b36','#1a1f24',false,1);man(1.3,1.74,.87,'#f1ece6','#51697a','#3b2a24',true,-1);
  g.save();g.translate(x0,y0);grid(g,fw,fh,1.5*d);g.restore();g.lineCap='butt';g.strokeStyle='#fff';g.lineWidth=3*d;const q=.32*u;g.beginPath();for(const[i,j]of[[0,0],[1,0],[1,1],[0,1]]){const X=x0+i*fw,Y=y0+j*fh,a=i?-q:q,b=j?-q:q;g.moveTo(X+a,Y);g.lineTo(X,Y);g.lineTo(X,Y+b)}g.stroke()}

/* ---------- AI model, kept on this device ---------- */
let loading=null,eyes=null,turning=null; // eyes counts people, ai reads the pose of one of them
const want=m=>aiMode===m?true:(turning??=ai.setOptions({runningMode:m}).then(()=>{aiMode=m}).finally(()=>{turning=null}),false);
function progress(p){$('prog').value=p}
async function bytes(url,part,base){const r=await fetch(url);if(!r.ok)throw Error(url+' '+r.status);const total={'lib/pose.json':7703727,'lib/engine.wasm':9574032,'lib/people.tflite':4602795}[url];
  if(!r.body){return new Uint8Array(await r.arrayBuffer())}
  const rd=r.body.getReader(),out=[];let n=0;for(;;){const{done,value}=await rd.read();if(done)break;out.push(value);n+=value.length;progress(base+Math.min(1,n/total)*part)}
  const a=new Uint8Array(n);let o=0;for(const c of out){a.set(c,o);o+=c.length}return a}
function loadAI(){return loading??=(async()=>{
  const{PoseLandmarker,ObjectDetector}=await import('./lib/vision.js');
  const model=Uint8Array.from(atob(JSON.parse(new TextDecoder().decode(await bytes('lib/pose.json',32,0))).data),c=>c.charCodeAt(0));await bytes('lib/engine.wasm',46,32);const who=await bytes('lib/people.tflite',20,78); // second read comes from the browser cache
  const make=delegate=>PoseLandmarker.createFromOptions({wasmLoaderPath:'lib/engine.js',wasmBinaryPath:'lib/engine.wasm'},{baseOptions:{modelAssetBuffer:model.slice(),delegate},runningMode:aiMode='VIDEO',numPoses:1});
  eyes=await ObjectDetector.createFromOptions({wasmLoaderPath:'lib/engine.js',wasmBinaryPath:'lib/engine.wasm'},{baseOptions:{modelAssetBuffer:who,delegate:'CPU'},runningMode:'VIDEO',scoreThreshold:.4,maxResults:12,categoryAllowlist:['person']});
  try{ai=await make('GPU')}catch{ai=await make('CPU')}
  loadAI.cpu=async()=>{try{ai.close()}catch{}aiMode='VIDEO';ai=await make('CPU')};progress(100);return ai})().catch(e=>{console.error(e);loading=null;aiFail=true;return null})}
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
  if(pref.mode==='view')kind='view';else if(pref.mode==='people'||pref.face==='user')kind='solo';else kind='view';cam={};ev=0;evAt=0;boost=1;pct=0;look();rate(null,null);count=raw0=0;tracks=[];seeAt=personAt=-1e9;resetPose();modes();tabs();thumbs();size();if(pref.mode!=='view'&&!ai&&!aiFail)await busy(t('load'),loadAI);
  if(!stream)return;running=true;last=0;requestAnimationFrame(loop)}
function fail(k){problem=k;$('problem').hidden=!k;$('problem').textContent=k?t(k==='denied'&&!window.claude?/FBAN|FBAV|Instagram|Line\/|TikTok|musical_ly|BytedanceWebview|MicroMessenger|; wv\)/i.test(navigator.userAgent)?'inapp':'blocked':k):'';if(k)show('start')}
function size(){const r=$('frame').getBoundingClientRect(),d=Math.min(devicePixelRatio||1,2);over.width=Math.round(r.width*d);over.height=Math.round(r.height*d);clear()}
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
  if(pref.mode==='view'){stepView(now);return}
  if(!ai){if(aiFail&&pref.mode==='auto'){if(kind!=='view')setKind('view',0);stepView(now);return}say('failai','');clear();return}
  const front=pref.face==='user',every={view:Math.max(350,seeMs*4),solo:Math.max(700,seeMs*7),group:Math.max(300,seeMs*3)}[kind];
  if(now-seeAt>every){seeAt=now;const t0=performance.now();try{track(eyes.detectForVideo(small,now).detections.map(d=>d.boundingBox).map(q=>[q.originX/288,q.originY/384,(q.originX+q.width)/288,(q.originY+q.height)/384]),now)}catch(e){console.warn('people',e)}seeMs=performance.now()-t0;if(kind!=='solo'||tracks.length>1)route(tracks.length,now);if(kind==='view')return}
  if(kind==='view'){if(!tracks.length)stepView(now);else{noCount();say('look','');clear()}return}
  const need=kind==='solo'?'VIDEO':'IMAGE';if(!want(need))return;
  const t0=performance.now();
  try{if(need==='VIDEO'){const lm=ai.detectForVideo(small,now).landmarks?.[0],b=lm&&body(lm,front),ok=b&&b.seen;route(tracks.length>1?tracks.length:ok||tracks.length?1:0,now);if(kind==='solo')step(ok?b:null,now)}
    else{const q=tracks.reduce((p,x)=>!p||(x.at??0)<(p.at??0)?x:p,null);if(q){q.at=now;const l=poseIn(small,q.box);if(l){q.b=body(l,front);q.c=middle(q.box)}else if(++q.miss>3)q.b=null}
      if(kind==='group'&&tracks.length===count)stepGroup(standing(front),now);else noCount()}errors=0}
  catch(e){if(++errors===2){running=false;loadAI.cpu().then(()=>{running=true;requestAnimationFrame(loop)}).catch(()=>{ai=null;aiFail=true;running=true;requestAnimationFrame(loop)})}return}
  const ms=performance.now()-t0;gapMs=Math.max(70,Math.min(400,ms*1.8));
  // Some phones run the model faster without the graphics chip.
  if(!slow.done){slow.ms+=ms;if(++slow.n>=8){slow.done=true;if(slow.ms/slow.n>130){const mine=stream;running=false;loadAI.cpu().catch(()=>{ai=null;aiFail=true}).finally(()=>{if(stream===mine&&mine&&!shooting){running=true;requestAnimationFrame(loop)}})}}}}
const slow={n:0,ms:0,done:false};

/* ---------- finding everybody ---------- */
let tracks=[],seeAt=-1e9,seeMs=0;const middle=q=>[(q[0]+q[2])/2,(q[1]+q[3])/2];
const overlap=(p,q)=>{const w=Math.min(p[2],q[2])-Math.max(p[0],q[0]),h=Math.min(p[3],q[3])-Math.max(p[1],q[1]);if(w<=0||h<=0)return 0;const A=x=>(x[2]-x[0])*(x[3]-x[1]);return w*h/(A(p)+A(q)-w*h)};
const main=boxes=>{const s=q=>Math.sqrt((q[2]-q[0])*(q[3]-q[1])),m=Math.max(0,...boxes.map(s));return boxes.filter(q=>s(q)>.4*m&&s(q)>.08)}; // passers-by far behind do not count
function track(boxes,now){const left=[...tracks],next=main(boxes).map(box=>{let o=null,best=.25;for(const x of left){const v=overlap(x.box,box);if(v>best){best=v;o=x}}if(o)left.splice(left.indexOf(o),1);return{miss:0,...o,box,seen:now}});
  for(const o of left)if(now-o.seen<700)next.push(o);if(boxes.length)personAt=now;tracks=next}
let personAt=-1e9;
// Pose of one person: cut them out of the picture first. Landmarks come back in 0..1 of the whole picture.
const cutout=Object.assign(document.createElement('canvas'),{width:256,height:256}).getContext('2d');
function poseIn(src,q){const W=src.width,H=src.height,w=(q[2]-q[0])*W,h=(q[3]-q[1])*H,s=Math.max(w,h)*1.25,x=(q[0]+q[2])/2*W-s/2,y=(q[1]+q[3])/2*H-s/2;cutout.fillStyle='#777';cutout.fillRect(0,0,256,256);
  const x0=Math.max(q[0]*W-w*.12,0),x1=Math.min(q[2]*W+w*.12,W),k=256/s;cutout.save();cutout.beginPath();cutout.rect((x0-x)*k,0,(x1-x0)*k,256);cutout.clip();cutout.drawImage(src,-x*k,-y*k,W*k,H*k);cutout.restore();
  const l=ai.detect(cutout.canvas).landmarks?.[0]?.map(p=>({...p,x:(x+p.x*s)/W,y:(y+p.y*s)/H,visibility:(y+p.y*s)/H>1.01?0:p.visibility}));if(!l)return null;const ex=(l[2].x+l[5].x)/2;return ex>q[0]-.03&&ex<q[2]+.03?l:null}
// Bodies from left to right as seen on the screen; a rough guess stands in until the pose of somebody is known.
function standing(front){return tracks.map(o=>{const c=middle(o.box),sx=front?-3:3;if(o.b){const dx=(c[0]-o.c[0])*sx,dy=(c[1]-o.c[1])*4,m=p=>[p[0]+dx,p[1]+dy],b={...o.b,eye:m(o.b.eye),nose:m(o.b.nose),ears:m(o.b.ears)};for(const k of'sewhka')b[k]=o.b[k].map(m);if(b.eye[1]>-.5)return b}
    const x=(front?1-c[0]:c[0])*3,w=(o.box[2]-o.box[0])*3,u=Math.min(w*.42,(o.box[3]-o.box[1])*1.2),y=o.box[1]*4+.8*u,p=(d,e)=>[[x-d,y+e],[x+d,y+e]],no=[0,0];return{eye:[x,y],nose:[x,y],ears:[x,y],s:p(.4*w,u),e:p(.45*w,2.3*u),w:p(.3*w,3*u),h:p(.25*w,3.2*u),k:p(.25*w,5*u),a:p(.25*w,7*u),vis:{s:[1,1],e:no,w:no,h:no,k:no,a:no},hips:false,seen:true}}).sort((a,b)=>a.eye[0]-b.eye[0])}

/* ---------- view or people, and how many ---------- */
let kind='solo',count=0,raw0=0,rawAt=0,lastEye=null,still0=null,seenScene=null,aimAt=null,sceneAt=0,wasView=0,calm=0;
function setKind(k,n){const other=k!==kind;kind=k;count=n;modes();if(other){hold=aligned=0;$('count').textContent='';resetPose();tabs();thumbs();clear()}}
function modes(){for(const m of['auto','view','people'])$('mode_'+m).setAttribute('aria-pressed',pref.mode===m);const s=kind==='view'?t('mode_view'):count>1?t('n_people').replace('#',count):t('one');$('mode_auto').textContent=pref.mode==='auto'&&stream?`${t('mode_auto')}: ${s}`:t('mode_auto');
  $('mode_people').textContent=pref.mode==='people'&&count>1?t('n_people').replace('#',count):t('mode_people')}
// The number of people must hold for a moment before the guide changes with it.
function route(n,now){if(n!==raw0){raw0=n;rawAt=now}
  if(n!==count&&now-rawAt>(n===0?1800:n<count?1200:500)){const k=n>1?'group':n?'solo':pref.mode==='auto'&&pref.face!=='user'?'view':'solo';
    if((n>2)!==(count>2)&&k==='group'&&kind==='group'){count=n;resetPose();thumbs()}setKind(k,n)}}
const countdown=now=>{hold||=now;const left=1800-(now-hold);$('count').textContent=left>0?Math.ceil(left/600):'';return left<=0};
const noCount=()=>{hold=0;$('count').textContent=''};
const crowd=()=>count===2?'pair':'crowd';let stand='';
function stepGroup(bs,now){const g=group(bs);findLines(g,now,bs);lost=0;
  if(!comp0){if(looks<5){say('look','');rate(null,null);clear();return}comp0=comp=chooseComp();thumbs()}
  const c=compareGroup(g,bs.length);if(smooth?.id==='group')for(const k of['dx','dy','zoom'])smooth[k]+=(c[k]-smooth[k])*.45;else smooth={...c,id:'group'};smooth.edge=c.edge;
  let what=order(smooth,wasOk?1.4:1);const framed=what==='ok',ang=angle(null,now,false),gap=Math.min(500,now-stepAt);stepAt=now;if(ang)what=ang;wasOk=framed&&!ang;
  if(now-tapAt>2500)focusOn(bs.reduce((p,q)=>q.s[1][0]-q.s[0][0]>p.s[1][0]-p.s[0][0]?q:p).eye,now);
  const l=bs.map(light),lit=Math.min(...l)<.2?'gdark':Math.max(...l)>.95?'hot':'';expose((Math.min(...l)+l.reduce((p,q)=>p+q)/l.length)/2,false,now);
  const id=stand||(pref[crowd()]!=='auto'?pref[crowd()]:pickGroup(bs)),bad=checkGroup(id,bs),turned=bs.some(b=>b.vis.e[0]+b.vis.e[1]>0&&head(b)==='back'),sl=stepsOf(id,[!bad]);if(/^q_/.test(bad))sl[0][0]=t(bad);if(turned)sl[2]=[t('back'),false];
  rate({place:near1.place(smooth.dx,smooth.dy),size:near1.size(smooth.zoom),level:near1.level(tilt?.roll),light:near1.light(Math.min(...l)),pose:(bad?.25:.75)+(turned?0:.25),comp:found()?1:.2},sl,wasOk&&poseGood>=2);
  if(!wasOk){noCount();aligned=0;if(framed)wasOk=true;poseGood=0;say(what,lit||(now%7000<3500?'n_'+comp:'c_'+crowd()));overlayGroup(bs,g,what);return}
  if(!aligned){aligned=now;try{navigator.vibrate?.(30)}catch{}}
  const want=pref[crowd()];if(want!=='auto')stand=want;else if(!stand||checkGroup(stand,bs))stand=pickGroup(bs);
  const miss=checkGroup(stand,bs);if(miss){poseBad=miss;poseGood=Math.max(-2,poseGood-1)}else poseGood=Math.min(4,poseGood+1);
  if(poseGood<2){noCount();say(miss?pref.auto&&now-aligned<7000?'gfix':'gfixpress':'still',miss?'gpose':lit);overlayGroup(bs,g,miss?'pose':'ok');return}
  if(pref.auto&&!found()&&compWait<(comp==='fore'?4000:pref.comp==='auto'?2500:7000)){compWait+=gap;noCount();say('fixcomp','n_'+comp);overlayGroup(bs,g,'ok');return}
  say(pref.auto?'gstill':'press',lit);overlayGroup(bs,g,'ok');if(pref.auto&&countdown(now))take(true)}
// A stand-in body for the shared line, mirror and doorway checks when nobody is there.
let viewBody=null,pick0=null;const spot=(x,y)=>({eye:[x,y],s:[[x-.2,y+.3],[x+.2,y+.3]],e:[[x-.2,y+.6],[x+.2,y+.6]],h:[[x-.15,y+1],[x+.15,y+1]]});
const vg=Object.assign(document.createElement('canvas'),{width:72,height:96}).getContext('2d',{willReadFrequently:true});
function follow(g72){ // keep hold of the thing the user tapped
  const p=pick0;if(!p.t){const x=Math.max(0,Math.min(58,Math.round(p.x*24-7))),y=Math.max(0,Math.min(82,Math.round(p.y*24-7)));p.t=new Float32Array(196);for(let j=0;j<14;j++)for(let i=0;i<14;i++)p.t[j*14+i]=g72[(y+j)*72+x+i];p.ox=p.x*24-x;p.oy=p.y*24-y;p.lx=x;p.ly=y;p.bad=0}
  const r=find(g72,72,96,p.t,14,14,p.lx-16,p.lx+16,p.ly-16,p.ly+16);if(r.s<.6){if(++p.bad>8)pick0=null;return}p.bad=0;p.lx=r.x;p.ly=r.y;p.x=(r.x+p.ox)/24;p.y=(r.y+p.oy)/24}
function stepView(now){if(now-sceneAt<200)return;const gap=Math.min(500,now-sceneAt);sceneAt=stepAt=now;gapMs=Math.max(gapMs,80);
  lg.save();if(pref.face==='user'){lg.translate(144,0);lg.scale(-1,1)}lg.drawImage(small,0,0,144,192);lg.restore();
  const im=lg.getImageData(0,0,144,192).data,s=scene(im);vg.drawImage(lg.canvas,0,0,72,96);const g72=grey(vg,72,96);
  let diff=0;if(still0)for(let i=0;i<g72.length;i++)diff+=Math.abs(g72[i]-still0[i]);diff/=g72.length;calm=still0&&diff<7?calm+gap:0;still0=g72;
  if(pick0){follow(g72);if(pick0){const old=s.thing;s.thing=old&&Math.abs(old.x-pick0.x)<old.w/2+.1&&Math.abs(old.y-pick0.y)<old.h/2+.1?old:{x:pick0.x,y:pick0.y,w:.75,h:.75}}}
  // Smooth what was seen; let it go only after a few misses.
  const p=seenScene;if(p){if(s.thing&&p.thing&&Math.hypot(s.thing.x-p.thing.x,s.thing.y-p.thing.y)<.7)for(const k of'xywh')s.thing[k]=p.thing[k]+(s.thing[k]-p.thing[k])*.5;else if(!s.thing&&p.thing&&p.tm<3){s.thing=p.thing;s.tm=(p.tm||0)+1}
    if(s.horizon!=null&&p.horizon!=null&&Math.abs(s.horizon-p.horizon)<.5)s.horizon=p.horizon+(s.horizon-p.horizon)*.5;else if(s.horizon==null&&p.horizon!=null&&(p.hm||0)<3){s.horizon=p.horizon;s.hm=(p.hm||0)+1}}
  s.tm??=0;seenScene=s;if(s.thing)votes.thing=(votes.thing||0)+1;if(s.horizon!=null)votes.horizon=(votes.horizon||0)+1;
  viewBody=s.thing?spot(s.thing.x,Math.max(.6,s.thing.y-.4)):spot(1.5,1.4);findLines(viewBody,now);
  if(!comp0){if(looks<5){say('look','');rate(null,null);clear();return}
    comp0=comp=pick0?'object':(votes.frame||0)>=3?'vframe':(votes.symm||0)>=3?'vsymm':(votes.horizon||0)>=4&&!(s.thing?.w>1.2)?'horizon':(votes.lines||0)>=4?'vlines':'object';thumbs()}
  const a=aim(comp==='middle'?'center':comp==='horizon'?'horizon':'object',s,aimAt),aimed=['horizon','object','middle'].includes(comp);aimAt=a;
  const has=comp==='horizon'||comp==='object'||comp==='middle'?!!a:found();
  let what=a&&aimed?order(a,wasOk?1.2:.85):comp==='vframe'&&door&&doorSeen>1?order({dx:1.5-(door.x0+door.x1)/2,dy:0,zoom:1},1):'ok';
  const framed=what==='ok',ang=angle(null,now,false);if(ang)what=ang;wasOk=framed&&!ang;poseGood=wasOk&&has?4:0;
  if(a&&now-tapAt>2500&&s.thing)focusOn([s.thing.x,s.thing.y],now);
  const m=mean(im),lit=m<.16?'vdark':m>.88?'vhot':'';expose(m,true,now);
  const place=!has?.15:a&&aimed?near1.place(a.dx,a.dy):1,lv=near1.level(tilt?.roll),lt=near1.light(m,.24,.82);
  rate({place,size:a&&aimed?near1.size(a.zoom):null,level:lv,light:lt,comp:has?1:.2},[[t('v_place'),place>=.82],...(lv==null?[]:[[t('v_level'),lv>=.9]]),[t('v_light'),lt>=.9]],wasOk&&has);
  if(has)compWait=0;else{compWait+=gap;if(pref.view==='auto'&&compWait>4000){newScene();return}} // the camera now points at something else
  if(!wasOk){noCount();aligned=0;if(framed)wasOk=true;say(what,lit||'n_'+comp);overlayView(s,a,what);return}
  if(!has){noCount();aligned=0;say(comp==='horizon'?'nohorizon':aimed?'nothing':comp==='vfore'?'press':'fixcomp',lit||'n_'+comp);overlayView(s,a,'');return}
  aligned||=now;say(pref.auto?'still':'press',lit);overlayView(s,a,'ok');if(!pref.auto)return;if(calm<800){noCount();return}if(countdown(now))take(true)}
let comp0='',byHand=false,wrongSide=0,turnedAt=0,compWait=0;
const placed=()=>POSES.map(p=>arrange(p,comp));
function newScene(){looks=0;votes={};sym=doorSeen=compWait=0;door=shape=null;still0=null;seenScene=null;aimAt=null;const p=pref[kind==='view'?'view':'comp'];comp0=p==='auto'?'':p;comp=comp0||(kind==='view'?'object':'thirds')}
let rolled=false,highBad=false,highFor=0,highSkip=false,poseGood=0,poseBad='',shooting=false,stepAt=0;
// Phone angle: level first, then height. '' when fine or when there is no sensor.
function angle(b,now,framed){if(!tilt||now-tiltAt>1500){tilt=null;return''}
  if(tilt.roll!=null){rolled=Math.abs(tilt.roll)>(rolled?2.5:5);if(rolled)return tilt.roll<0?'rollL':'rollR'}
  if(!framed||!b||pref.face==='user'||highSkip)return'';
  const[want,tol]=HEIGHT[pose.id],d=rise(b,tilt.pitch)-want;highBad=Math.abs(d)>tol*(highBad?.6:1);
  if(!highBad)return'';highFor+=Math.min(500,now-stepAt);if(highFor>9000)highSkip=true; // the estimate can be wrong: do not insist
  return d>0?'raise':'lower'}
function step(b,now){
  if(!b){lost++;if(lost>4){smooth=null;hold=aligned=0;wasOk=false;$('count').textContent='';if(lost>25){autoPose=null;newScene()}lines=[];doorSeen=0;say('noone','c_'+pose.id);rate(null,poseSteps(null));overlay(null,'')}return}
  lost=0;findLines(b,now);
  if(!comp0){if(looks<5){say('look','');rate(null,null);overlay(null,'');return}comp0=comp=chooseComp();setPose();thumbs()} // the app looks at the scene first, then chooses
  if(pref.pose==='auto'&&!autoPose){autoPose=pick(b,placed(),flipPose);setPose()}
  // Leave the empty side where the person looks, unless the user turned the pose by hand.
  const g=gaze(b);if(!byHand&&g&&(pose.eye[0]-1.5)*g>.2){wrongSide||=now;if(now-wrongSide>1500&&now-turnedAt>5000){turnedAt=now;wrongSide=0;flipped=!flipped;setPose()}}else wrongSide=0;
  const c=compare(b,pose);if(smooth&&smooth.id===pose){for(const k of['dx','dy','zoom','pose'])smooth[k]+=(c[k]-smooth[k])*.45}else smooth={...c,id:pose};
  let what=order(smooth,wasOk?1.4:1);const framed=what==='ok',ang=angle(b,now,framed),gap=Math.min(500,now-stepAt);stepAt=now;if(ang)what=ang;wasOk=framed&&!ang;state=what;
  if(now-tapAt>2500)focusOn(b.eye,now);
  const face=light(b),lit=face<.24?'dark':face>.93?'hot':'';expose(face,false,now);
  const steps=poseSteps(b);rate({place:near1.place(smooth.dx,smooth.dy),size:near1.size(smooth.zoom),level:near1.level(tilt?.roll),light:near1.light(face),pose:(check(b,pose)?.25:.75)+(head(b)?0:.25),comp:found()?1:.2},steps,wasOk&&poseGood>=2);
  if(!wasOk){hold=aligned=0;if(framed)wasOk=true;poseGood=0;anchor=null;$('count').textContent='';say(what,lit||(now%7000<3500?'n_'+comp:'c_'+pose.id));overlay(b,what);return}
  if(!aligned){aligned=now;try{navigator.vibrate?.(30)}catch{}}
  if(anchor&&Math.hypot(anchor[0]-b.eye[0],anchor[1]-b.eye[1])>.13){anchor=null;hold=0;$('count').textContent=''}
  anchor??=b.eye;
  // The app only shoots by itself when the person is in the chosen pose; the button always works.
  const miss=check(b,pose);if(miss){poseBad=miss;poseGood=Math.max(-2,poseGood-1)}else poseGood=Math.min(4,poseGood+1);
  const ready=poseGood>=2;
  // In "choose for me", change to a pose the person is already doing instead of insisting.
  if(!ready&&pref.pose==='auto'&&now-aligned>3000){const fits=placed().filter(p=>!check(b,p));if(fits.length){autoPose=pick(b,fits,flipPose);flipped=false;setPose();return}}
  if(!ready&&!miss){hold=0;$('count').textContent='';say('still',lit);overlay(b,what);return}
  if(!ready){hold=0;$('count').textContent='';say(pref.auto&&now-aligned<7000?'fix':'fixpress','pose');overlay(b,'pose');return}
  // Give the user a few seconds to use the scene, then shoot anyway: these signs can be missed.
  if(pref.auto&&!found()&&compWait<(comp==='fore'?4000:pref.comp==='auto'?2500:7000)){compWait+=gap;hold=0;$('count').textContent='';say('fixcomp','n_'+comp);overlay(b,what);return}
  say(pref.auto?'still':'press',lit);
  // The pose model can see a body in a pattern, so the people finder must have seen somebody too.
  if(pref.auto&&now-personAt>4000){hold=0;$('count').textContent=''}
  else if(pref.auto&&ready){hold||=now;const left=1800-(now-hold);$('count').textContent=left>0?Math.ceil(left/600):'';if(left<=0){overlay(b,what);take(true);return}}
  overlay(b,what)}
function say(k,h){const front=pref.face==='user',key=front&&TEXT.th['f'+k]?'f'+k:k,now=performance.now();
  if(key!==shown&&(now-shownAt>450||key==='still'||key==='gstill'||key==='press'||key==='snap')){shown=key;shownAt=now;$('order').textContent=t(key);speak(t(key))}
  const text=h==='pose'||h==='gpose'?t(h==='pose'?'tell':'gtell')+t(poseBad):h?t(h):'';$('hint').hidden=!text;if($('hint').textContent!==text)$('hint').textContent=text}
let voiceOn=false,spoke=0;
const voiceFor=()=>{try{return speechSynthesis.getVoices().find(v=>v.lang.replace('_','-').startsWith(pref.lang))}catch{}};
function voices(){const v=voiceFor();$('voice').hidden=!v;if(!v)voiceOn=false;$('voice').setAttribute('aria-pressed',voiceOn)}
function speak(s){if(!voiceOn||performance.now()-spoke<1500)return;const v=voiceFor();if(!v)return;spoke=performance.now();speechSynthesis.cancel();const u=new SpeechSynthesisUtterance(s);u.voice=v;u.lang=v.lang;speechSynthesis.speak(u)}
try{speechSynthesis.addEventListener('voiceschanged',voices)}catch{}

/* ---------- photo ---------- */
const viewTone=m=>Math.max(.86,Math.min(1.12,toneFor(m))); // evenings may stay dark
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
  if(!video.videoWidth||shooting)return;shooting=true;running=false;$('count').textContent='';const good=auto||(wasOk&&poseGood>=2),mine=stream,shotPct=$('card').hidden||!pct?0:lastPct;rate(null,null);
  try{const[x,y,w,h]=box(video.videoWidth,video.videoHeight),front=pref.face==='user';
    const frame=canvas(w,h);frame.getContext('2d').drawImage(video,x,y,w,h,0,0,frame.width,frame.height);sg.drawImage(frame,0,0,288,384);
    let f=null;if(kind==='group'){const b=standing(front);if(b.length){running=true;f=b.reduce((n,q)=>n+light(q),0)/b.length;running=false}}
    else if(ai&&kind==='solo'&&lost===0&&aiMode==='VIDEO')try{const r=ai.detectForVideo(small,performance.now()).landmarks?.[0];if(r){running=true;f=light(body(r,front));running=false}}catch{running=false}
    if(!matchMedia('(prefers-reduced-motion:reduce)').matches)$('flash').animate([{opacity:.9},{opacity:0}],250);
    say('snap','');ctx.clearRect(0,0,over.width,over.height);const ph=await sensorPhoto();if(stream!==mine)return; // closed while waiting
    let src=frame,r={x:0,y:0,w:frame.width,h:frame.height};if(ph&&ph.width*ph.height>w*h){const m=matchPhoto(ph,frame);if(m&&m.w>w){src=ph;r=m}}
    raw=canvas(r.w,r.h);const g=raw.getContext('2d');if(front){g.translate(raw.width,0);g.scale(-1,1)}g.drawImage(src,r.x,r.y,r.w,r.h,0,0,raw.width,raw.height);ph?.close();
    gamma=f==null?viewTone(mean(sg.getImageData(0,0,288,384).data)):toneFor(f);reason=[good?'r1':'r0'];mark=shotPct;if(good&&kind==='group')reason.push('ggroup');if(good&&found()&&t('g_'+comp)!=='g_'+comp)reason.push('g_'+comp);reason.push('r2');
    stop();from='cam';finish()}
  finally{shooting=false}}
let from='cam';
const mul=(a,b)=>a.map((r,i)=>i>2?r:[0,1,2,3].map(j=>r[0]*b[0][j]+r[1]*b[1][j]+r[2]*b[2][j]+(j===3?r[3]:0)));
function matrix(n,v){const I=(a,o=0)=>[[a,0,0,o],[0,a,0,o],[0,0,a,o]];
  if(n==='brightness')return I(v);if(n==='contrast')return I(v,(1-v)*127.5);
  if(n==='saturate')return[[.213+.787*v,.715-.715*v,.072-.072*v,0],[.213-.213*v,.715+.285*v,.072-.072*v,0],[.213-.213*v,.715-.715*v,.072+.928*v,0]];
  const k=1-v;return[[.393+.607*k,.769-.769*k,.189-.189*k,0],[.349-.349*k,.686+.314*k,.168-.168*k,0],[.272-.272*k,.534-.534*k,.131+.869*k,0]]}
// Light of each part of the photo, on a small smooth grid, and the darkest and brightest levels.
function lightMap(src){const w=48,h=Math.max(8,Math.round(48*src.height/src.width)),d=shrink(src,0,0,src.width,src.height,w,h).getImageData(0,0,w,h).data;let m=new Float32Array(w*h);const bins=new Uint32Array(256);
  for(let i=0;i<m.length;i++){const l=.2126*d[i*4]+.7152*d[i*4+1]+.0722*d[i*4+2];m[i]=l/255;bins[l|0]++}
  const at=f=>{let n=0;for(let i=0;i<256;i++)if((n+=bins[i])>=f*m.length)return i;return 255},lo=Math.min(16,at(.01)*.7),hi=Math.max(215,at(.985)),avg=m.reduce((p,q)=>p+q)/m.length;
  for(let k=0;k<2;k++)for(const[dx,dy]of[[1,0],[0,1]]){const o=new Float32Array(m.length);for(let y=0;y<h;y++)for(let x=0;x<w;x++){let s=0,n=0;for(let q=-3;q<4;q++){const X=x+q*dx,Y=y+q*dy;if(X<0||Y<0||X>=w||Y>=h)continue;s+=m[Y*w+X];n++}o[y*w+x]=s/n}m=o}
  return{w,h,m,lo,hi,avg}}
// Automatic light for the photo: opens the shadows, holds back what is too bright, and uses the whole range. Then the chosen colours.
function develop(src,style,gam){const c=document.createElement('canvas');c.width=src.width;c.height=src.height;const g=c.getContext('2d',{willReadFrequently:true});g.drawImage(src,0,0);
  let M=[[1,0,0,0],[0,1,0,0],[0,0,1,0]];for(const[n,v]of style.f)M=mul(matrix(n,v),M);
  const L=lightMap(src),open=L.avg<.2?.16:.34,N=64,lut=new Float32Array(N*256); // night scenes may stay dark
  // Row e of the table holds one strength of the curve: exponents from .5 to 1.5.
  for(let e=0;e<N;e++)for(let i=0;i<256;i++)lut[e*256+i]=255*Math.pow(Math.max(0,Math.min(1,(i-L.lo)/(L.hi-L.lo))),.5+e/(N-1));
  const E=L.m.map(m=>{const e=gam*(m<.46?1-open*(1-m/.46):m>.7?1+.5*(m-.7)/.3:1);return(Math.max(.5,Math.min(1.5,e))-.5)*(N-1)});
  const[A,B,C]=M,W=c.width,row=new Float32Array(L.w);
  for(let y0=0;y0<c.height;y0+=256){const h=Math.min(256,c.height-y0),im=g.getImageData(0,y0,W,h),d=im.data;
    for(let y=0,i=0;y<h;y++){const fy=Math.max(0,Math.min(L.h-1.001,(y0+y+.5)/c.height*L.h-.5)),j=fy|0,ty=fy-j;for(let x=0;x<L.w;x++)row[x]=E[j*L.w+x]*(1-ty)+E[(j+1)*L.w+x]*ty;
      for(let x=0;x<W;x++,i+=4){const fx=Math.max(0,Math.min(L.w-1.001,(x+.5)/W*L.w-.5)),q0=fx|0,e=row[q0]+(row[q0+1]-row[q0])*(fx-q0),k=(e|0)*256,te=e-(e|0),k2=k+256<lut.length?k+256:k;
        const v=n=>lut[k+n]+(lut[k2+n]-lut[k+n])*te,r=v(d[i]),q=v(d[i+1]),b=v(d[i+2]);
        d[i]=A[0]*r+A[1]*q+A[2]*b+A[3];d[i+1]=B[0]*r+B[1]*q+B[2]*b+B[3];d[i+2]=C[0]*r+C[1]*q+C[2]*b+C[3]}}g.putImageData(im,0,y0)}
  return c}
const toBlob=c=>new Promise(r=>c.toBlob(r,'image/jpeg',.93));let blob=null,before='',job=0;
let mark=0;const goodText=()=>[mark?`${t('pretty')} ${mark}%`:'',...reason.map(t),raw?`${raw.width}×${raw.height}`:''].filter(Boolean).join(' · ');
async function finish(){show('done');const me=++job;blob=null;$('save').disabled=true;$('good').textContent=goodText();$('savemsg').textContent=t('hold');
  await new Promise(r=>setTimeout(r,20));
  const style=STYLES.find(s=>s.id===pref.style),kk=1080/raw.width;
  if(kk<.8){const q=await toBlob(develop(shrink(raw,0,0,raw.width,raw.height,1080,raw.height*kk).canvas,style,gamma));if(me!==job)return;const u=URL.createObjectURL(q);$('shot').src=u;setTimeout(()=>URL.revokeObjectURL(u),20000);await new Promise(r=>setTimeout(r,30))}
  const b0=await toBlob(raw),b=await toBlob(develop(raw,style,gamma));if(me!==job)return;$('save').disabled=false;
  URL.revokeObjectURL(before);URL.revokeObjectURL(shotUrl);blob=b;before=URL.createObjectURL(b0);shotUrl=URL.createObjectURL(b);$('shot').src=shotUrl}
async function fromFile(file){
  mark=0;let im;try{im=await createImageBitmap(file,{imageOrientation:'from-image'})}catch{fail('badfile');return}
  fail('');await busy(t('work'),async()=>{
    if(!ai&&!aiFail)await loadAI();const k=Math.min(1,3000/Math.max(im.width,im.height)),W=Math.round(im.width*k),H=Math.round(im.height*k);
    const c=document.createElement('canvas');c.width=W;c.height=H;c.getContext('2d').drawImage(im,0,0,W,H);let lm=null,all=[];
    if(ai)try{const s=document.createElement('canvas'),q=640/Math.max(W,H);s.width=W*q;s.height=H*q;s.getContext('2d').drawImage(c,0,0,s.width,s.height);
      await turning;if(!want('IMAGE'))await turning;
      const bx=main(eyes.detectForVideo(s,performance.now()).detections.map(d=>d.boundingBox).map(q=>[q.originX/s.width,q.originY/s.height,(q.originX+q.width)/s.width,(q.originY+q.height)/s.height]));
      all=bx.map(q=>poseIn(s,q)).filter(Boolean);if(!all.length){const l=ai.detect(s).landmarks?.[0];if(l)all=[l]}all=all.filter(l=>Math.min(l[11].visibility??1,l[12].visibility??1)>.4);
      lm=all[0];if(bx.length>Math.max(1,all.length)){all=bx.map(q=>{const w=q[2]-q[0],h=q[3]-q[1];return Array.from({length:33},(_,i)=>({x:i<11?(q[0]+q[2])/2:i%2?q[2]-w*.1:q[0]+w*.1,y:q[1]+h*(i<11?.12:i<13?.28:i<23?.5:.95),visibility:1}))})}}catch(e){console.error(e)}
    if(lm&&Math.min(lm[11].visibility??1,lm[12].visibility??1)<.4)lm=null;
    if(lm){const many=all.length>1,r=many?cropGroup(W,H,all)??{x:0,y:0,w:W,h:H}:crop(W,H,lm);raw=document.createElement('canvas');raw.width=Math.round(r.w);raw.height=Math.round(r.h);raw.getContext('2d').drawImage(c,r.x,r.y,r.w,r.h,0,0,raw.width,raw.height);
      sg.drawImage(raw,0,0,288,384);const m=lm.map(p=>({...p,x:(p.x*W-r.x)/r.w,y:(p.y*H-r.y)/r.h}));gamma=toneFor(light(body(m,false)));reason=[many?r.w<W-2?'r5':'r6':'r3']}
    else{raw=c;sg.drawImage(c,0,0,288,384);gamma=viewTone(mean(sg.getImageData(0,0,288,384).data));reason=['r4']}
    if(reason[0]!=='r4')reason.push('r2')});
  from='file';finish()}

/* ---------- controls ---------- */
function setPose(){const p=pref.pose==='auto'?(autoPose??POSES[0]):POSES.find(x=>x.id===pref.pose);const q=arrange(p,comp);pose=kind!=='solo'?null:flipped?flipPose(q):q;smooth=null;hold=aligned=0;wasOk=false;$('count').textContent=''}
function resetPose(){newScene();byHand=false;wrongSide=0;highSkip=highBad=false;highFor=poseGood=0;lines=[];focusPt=null;focusAt=-1e9;autoPose=null;flipped=false;lost=0;shown='';stand='';pick0=lastEye=null;setPose()}
const bust=(g,x,y,s,look=0)=>{g.beginPath();g.ellipse(x+look*s*.1,y,s*.42,s*.54,0,0,7);g.fill();g.beginPath();g.moveTo(x-s*.95,96);g.lineTo(x-s*.95,y+s*1.35);g.quadraticCurveTo(x-s*.9,y+s*.85,x-s*.2,y+s*.72);g.lineTo(x+s*.2,y+s*.72);g.quadraticCurveTo(x+s*.9,y+s*.85,x+s*.95,y+s*1.35);g.lineTo(x+s*.95,96);g.fill();if(look){g.beginPath();g.moveTo(x+look*s*.42,y-s*.12);g.lineTo(x+look*s*.72,y+s*.1);g.lineTo(x+look*s*.4,y+s*.18);g.fill()}};
const STAND={side:[[23,34,13],[49,34,13]],facing:[[21,34,13,1],[51,34,13,-1]],level:[[25,26,13],[48,48,13]],row:[[14,36,10],[36,36,10],[58,36,10]],peak:[[16,46,11],[56,46,11],[36,24,11]]};
function button(box,key,id,label,art){const b=document.createElement('button');b.setAttribute('aria-pressed',pref[key]===id);if(art)b.append(art);else b.className='plain';b.append(label);b.onclick=()=>{pref[key]=id;keep();resetPose();thumbs();clear()};box.append(b)}
const mini=draw=>{const c=document.createElement('canvas');c.width=72;c.height=96;const g=c.getContext('2d');g.fillStyle=g.strokeStyle='#f4f6f7';draw(g);return c};
const drawing=id=>{const s=document.createElement('span');s.className='art';s.innerHTML=picture(id);return s};
function thumbs(){const box=$('poses');box.replaceChildren();
  if(kind==='group'){const k=crowd();for(const id of['auto',...GROUPS[k]])button(box,k,id,t('p_'+id),id==='auto'?null:mini(g=>{for(const q of STAND[id]){bust(g,...q)}}))}
  else for(const p of[{id:'auto'},...POSES])button(box,'pose',p.id,t('p_'+p.id),p.eye?mini(g=>limbs(g,p,24,0)):null);
  const cb=$('comps'),key=kind==='view'?'view':'comp';cb.replaceChildren();for(const id of['auto',...(kind==='view'?VIEWS:COMPS)])button(cb,key,id,id==='auto'&&pref[key]==='auto'&&comp0&&running?`${t('k_auto')}: ${t('k_'+comp0)}`:t('k_'+id),id==='auto'?null:drawing(id));
  const on=cb.querySelector('[aria-pressed=true]');if(on)cb.scrollLeft=on.offsetLeft-cb.offsetLeft-12}
function chips(){for(const id of['styles','styles2']){const box=$(id);box.replaceChildren();for(const s of STYLES){const b=document.createElement('button');b.textContent=t('s_'+s.id);b.setAttribute('aria-pressed',pref.style===s.id);
    b.onclick=()=>{pref.style=s.id;keep();chips();if(!$('done').hidden)finish()};box.append(b)}}
  look()}
const fig=(x,y)=>`<circle cx="${x}" cy="${y}" r="9" fill="#1a2228"/><path d="M${x-13} ${y+44}v-20q0-12 13-12t13 12v20z" fill="#f1ece6"/>`,rule='<path d="M40 0v90M80 0v90M0 30h120M0 60h120" stroke="#fff" stroke-opacity=".7"/>';
const cup='<path d="M-15-17h30l-3 32q-12 5-24 0z" fill="#f4f6f7"/><path d="M15-9h6q7 9-9 15" fill="none" stroke="#f4f6f7" stroke-width="4"/><path d="M-15-17h30l-.6 6h-28.8z" fill="#7a5a48"/>';
const hill='<path d="M0 74h120v16H0z" fill="#d9dfe3"/>',yellow='fill="none" stroke="#5fd698" stroke-width="3.5" stroke-linejoin="round" stroke-linecap="round"';
const mounts='<path d="M0 60 24 32 46 54 74 24l46 34v6H0z" fill="#5b788b"/>';
const ART={horizon:`<rect width="120" height="90" fill="#c9d3da"/><circle cx="84" cy="22" r="8" fill="#fff3e2"/>${mounts}<path d="M0 60h120v30H0z" fill="#2f4757"/>${rule}<path d="M3 60h114" ${yellow}/>`,
 object:`<rect width="120" height="90" fill="#8b7768"/>${rule}<g transform="translate(80 58)">${cup}</g><circle cx="80" cy="60" r="21" ${yellow}/>`,
 middle:`<rect width="120" height="90" fill="#8b7768"/><path d="M60 0v90M0 45h120" stroke="#fff" stroke-opacity=".7"/><g transform="translate(57 45) scale(1.4)">${cup}</g>`,
 vlines:`<rect width="120" height="90" fill="#c9d3da"/>${mounts}<path d="M0 58h120v32H0z" fill="#4d6a5c"/><path d="M10 90 57 58h6l47 32z" fill="#d9dfe3"/><path d="M10 90 57 58M110 90 63 58" ${yellow}/>`,
 vsymm:`<rect width="120" height="90" fill="#c9d3da"/><path d="M0 45 34 20l26 18 26-18 34 25z" fill="#5b788b"/><path d="M0 45h120v45H0z" fill="#9fb8c9"/><path d="M0 45 34 70l26-18 26 18 34-25z" fill="#47616f"/><path d="M60 0v90" ${yellow} stroke-dasharray="5 6"/>`,
 vframe:`<rect width="120" height="90" fill="#22303a"/><path d="M32 90V42q0-30 28-30t28 30v48z" fill="#c9d3da"/><path d="M32 72 50 50l12 14 10-10 16 18v18H32z" fill="#5b788b"/><path d="M32 90V42q0-30 28-30t28 30v48" ${yellow}/>`,
 vfore:`<rect width="120" height="90" fill="#c9d3da"/>${mounts}<path d="M0 60h120v30H0z" fill="#9fb8c9"/><g fill="#33604c"><ellipse cx="10" cy="62" rx="26" ry="13" transform="rotate(-50 10 62)"/><ellipse cx="30" cy="78" rx="26" ry="12" transform="rotate(-20 30 78)"/><ellipse cx="4" cy="36" rx="20" ry="10" transform="rotate(-70 4 36)"/></g>`,
 thirds:`<rect width="120" height="90" fill="#5b788b"/>${fig(40,34)}${rule}<circle cx="40" cy="30" r="5" fill="#1a2228" stroke="#fff"/>`,
 lines:`<rect width="120" height="90" fill="#9fb8c9"/><path d="M0 44h120v46H0z" fill="#3f5566"/><path d="M8 90 56 44h10l46 46z" fill="#d9dfe3"/><path d="M60 88v-8m0-6v-6" stroke="#3f5566" stroke-width="3"/><g transform="translate(30.500 14) scale(.5)">${fig(60,28)}</g>`,
 space:`<rect width="120" height="90" fill="#9fb8c9"/><path d="M0 74h120v16H0z" fill="#d9dfe3"/>${fig(86,40)}<path d="M66 40H22m9-8-9 8 9 8" stroke="#fff" stroke-width="4" fill="none" stroke-linecap="round"/>`,
 light:`<rect width="120" height="90" fill="#2f4757"/><path d="M0 0h50l46 90H0z" fill="#c9b6a8"/><circle cx="16" cy="16" r="9" fill="#fff3e2"/>${fig(58,40)}`,
 center:`<rect width="120" height="90" fill="#9fb8c9"/>${hill}${fig(60,38)}<path d="M60 0v90M0 45h120" stroke="#fff" stroke-opacity=".7"/><path d="M38 20h44v68H38z" ${yellow}/>`,
 diagonal:`<rect width="120" height="90" fill="#9fb8c9"/><path d="M0 90 120 18v72z" fill="#5b788b"/><g transform="rotate(-14 60 50)">${fig(60,26)}</g><path d="M4 86 116 19" ${yellow}/>`,
 fore:`<rect width="120" height="90" fill="#c9b6a8"/>${fig(80,34)}<g fill="#33604c"><ellipse cx="10" cy="62" rx="26" ry="13" transform="rotate(-50 10 62)"/><ellipse cx="30" cy="78" rx="26" ry="12" transform="rotate(-20 30 78)"/><ellipse cx="4" cy="36" rx="20" ry="10" transform="rotate(-70 4 36)"/></g>`,
 symm:`<rect width="120" height="90" fill="#2f4757"/><path d="M0 0 44 26v44L0 90zM120 0 76 26v44l44 20z" fill="#6d8798"/><path d="M14 18v58M28 24v48M106 18v58M92 24v48" stroke="#2f4757" stroke-width="4"/>${fig(60,40)}<path d="M60 0v90" ${yellow} stroke-dasharray="5 6"/>`,
 frame:`<rect width="120" height="90" fill="#2f4757"/><path d="M36 10h48v80H36z" fill="#9fb8c9"/>${fig(60,44)}<path d="M36 90V10h48v80" ${yellow}/>`,
 tri:`<rect width="120" height="90" fill="#5b788b"/><circle cx="60" cy="18" r="9" fill="#1a2228"/><path d="M60 32v24M60 36 40 46l16 10M60 36l20 10-16 10" stroke="#f1ece6" stroke-width="9" fill="none" stroke-linecap="round" stroke-linejoin="round"/><path d="M58 58 40 86M62 58l18 28" stroke="#1d2b36" stroke-width="10" stroke-linecap="round"/><path d="M60 8 96 87H24z" ${yellow}/>`};
const picture=id=>`<svg viewBox="0 0 120 90" aria-hidden="true">${ART[id]}</svg>`;
const TABS=['comps','poses','styles'];let tabOn='comps';
// A view has no pose tab and nothing to flip.
function tabs(){const v=kind==='view';$('tab_poses').hidden=v;$('flip').hidden=kind!=='solo';const on=v&&tabOn==='poses'?'comps':tabOn;for(const x of TABS){$(x).hidden=x!==on;$('tab_'+x).setAttribute('aria-selected',x===on)}}
// Feedback for the demo: nothing is sent from here, the phone's own share sheet (or a copied text) carries it.
const fb={};function fbDraw(){const box=$('fbq');box.replaceChildren();for(const q of['f1','f2','f3']){const d=document.createElement('div'),s=document.createElement('span');s.textContent=t(q);d.append(s);for(const v of['yes','no']){const b=document.createElement('button');b.textContent=t(v);b.setAttribute('aria-pressed',fb[q]===v);b.setAttribute('aria-label',t(q)+' '+t(v));b.onclick=()=>{fb[q]=v;fbDraw()};d.append(b)}box.append(d)}}
$('fb1').onclick=()=>{$('fbmsg').hidden=true;$('fbbox').showModal()};$('fbclose').onclick=()=>$('fbbox').close();
$('fbsend').onclick=async()=>{const ua=navigator.userAgent,phone=[/Android [\d.]+|iPhone OS [\d_]+/.exec(ua)?.[0],/(Chrome|Version)\/\d+/.exec(ua)?.[0]].filter(Boolean).join(', ');
  const text=[t('title')+' (demo)',...['f1','f2','f3'].filter(q=>fb[q]).map(q=>t(q)+': '+t(fb[q])),$('fbnote').value.trim(),phone].filter(Boolean).join('\n'),m=$('fbmsg');
  if(navigator.share)try{await navigator.share({text});$('fbbox').close();return}catch(e){if(e.name==='AbortError')return}
  try{await navigator.clipboard.writeText(text);m.textContent=t('copied')}catch{m.textContent=t('nocopy')+'\n\n'+text}m.hidden=false};
function words(){document.documentElement.lang=pref.lang;document.querySelectorAll('[data-t]').forEach(e=>e.textContent=t(e.dataset.t));document.title=t('title');for(const i of['lang1','lang2']){const s=$(i);if(!s.options.length)for(const l in LANGS)s.add(new Option(LANGS[l],l));s.value=pref.lang;s.setAttribute('aria-label',t('a_lang'))}
  $('hero').setAttribute('aria-label',t('a_hero'));$('shutter').setAttribute('aria-label',t('a_shutter'));$('shot').alt=t('a_shot');
  $('auto').textContent=t(pref.auto?'autoOn':'autoOff');$('auto').setAttribute('aria-pressed',pref.auto);$('tiplist').innerHTML=[['t_view'],...VIEWS.map(c=>[c,'k_'+c,'n_'+c]),['t_people'],...COMPS.map(c=>[c,'k_'+c,'n_'+c]),['space','t2','t2b'],['light','t3','t3b']].map(([c,h,n])=>!h?`<h3>${t(c)}</h3>`:`<div>${picture(c)}<b>${t(h)}</b><span>${t(n)}</span></div>`).join('');
  fbDraw();if(problem)fail(problem);if(!$('done').hidden)$('good').textContent=goodText();shown='';modes();thumbs();chips();voices()}
for(const x of TABS)$('tab_'+x).onclick=()=>{tabOn=x;tabs();if(x==='comps')thumbs()};
for(const m of['auto','view','people'])$('mode_'+m).onclick=async()=>{if(pref.mode===m)return;pref.mode=m;keep();if(m==='view'&&pref.face==='user'){pref.face='environment';start();return}
  noCount();raw0=0;rawAt=performance.now();kind=m==='people'?'solo':m==='view'?'view':kind;if(m!=='auto')count=0;resetPose();modes();tabs();thumbs();clear();
  if(m!=='view'&&!ai&&!aiFail&&stream){running=false;const mine=stream;await busy(t('load'),loadAI);if(stream===mine&&!running){running=true;requestAnimationFrame(loop)}}};
for(const i of['lang1','lang2'])$(i).onchange=()=>{pref.lang=$(i).value;keep();words()};
for(const i of['tips1','tips2'])$(i).onclick=()=>{$('tipbox').showModal();$('tipbox').scrollTop=0};$('tipclose').onclick=()=>$('tipbox').close();
$('open').onclick=start;$('back').onclick=()=>{stop();show('start')};
$('auto').onclick=()=>{pref.auto=!pref.auto;keep();hold=0;$('count').textContent='';words()};
$('flip').onclick=()=>{byHand=true;flipped=!flipped;setPose();clear()};
$('swap').onclick=()=>{pref.face=pref.face==='user'?'environment':'user';if(pref.face==='user'&&pref.mode==='view')pref.mode='auto';keep();start()};
$('voice').onclick=()=>{voiceOn=!voiceOn;voices();if(voiceOn){spoke=0;speak($('order').textContent)}};
$('frame').onclick=e=>{const r=$('frame').getBoundingClientRect(),now=performance.now();focusAt=-1e9;const pt=[(e.clientX-r.left)/r.width*3,(e.clientY-r.top)/r.height*4];focusPt=null;focusOn(pt,now);focusPt=pt;tapAt=now;if(kind==='view'&&running){pick0={x:pt[0],y:pt[1]};if(!['object','middle','horizon'].includes(comp)){comp0=comp='object';thumbs()}else if(comp==='horizon'&&pref.view==='auto'){comp0=comp='object';thumbs()}seenScene=aimAt=null;noCount()}};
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
setPose();words();tabs();hero();document.documentElement.dataset.ready='1';
