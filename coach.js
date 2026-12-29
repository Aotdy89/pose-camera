// Pure geometry: no DOM here, so it can be tested in Node.
const mid=(a,b)=>[(a[0]+b[0])/2,(a[1]+b[1])/2],dist=(a,b)=>Math.hypot(a[0]-b[0],a[1]-b[1]);
// 33 MediaPipe landmarks -> frame units (3 wide, 4 high)
export function body(lm,mirror){
  const q=i=>[(mirror?1-lm[i].x:lm[i].x)*3,lm[i].y*4],v=i=>lm[i].visibility??1;
  const pair=(l,r)=>[q(r),q(l)]; // a person facing the camera has their right side on the left of the screen
  const b={eye:mid(q(2),q(5)),nose:q(0),ears:mid(q(7),q(8)),s:pair(11,12),e:pair(13,14),w:pair(15,16),h:pair(23,24),k:pair(25,26),a:pair(27,28)};
  b.vis={s:[v(12),v(11)],e:[v(14),v(13)],w:[v(16),v(15)],h:[v(24),v(23)],k:[v(26),v(25)],a:[v(28),v(27)]};
  b.hips=Math.min(...b.vis.h)>.5&&mid(...b.h)[1]<4.05;
  b.seen=Math.min(...b.vis.s)>.4&&b.eye[0]>-.1&&b.eye[0]<3.1&&b.eye[1]>-.1;
  return b}
const size=(p,hips)=>dist(p.eye,mid(...(hips?p.h:p.s)));
const LIMBS=[['s','e'],['e','w'],['h','k'],['k','a']];
export function poseScore(b,p){let best=0;
  for(const sw of[0,1]){let sum=0,n=0;
    for(const[x,y]of LIMBS)for(const i of[0,1]){const j=sw?1-i:i;
      if(b.vis[x][j]<.5||b.vis[y][j]<.5||p[y][i][1]>4)continue;
      const u=[b[y][j][0]-b[x][j][0],b[y][j][1]-b[x][j][1]],t=[p[y][i][0]-p[x][i][0],p[y][i][1]-p[x][i][1]];
      sum+=Math.max(0,(u[0]*t[0]+u[1]*t[1])/((Math.hypot(...u)*Math.hypot(...t))||1));n++}
    if(n)best=Math.max(best,sum/n)}
  return best}
export function compare(b,p){return{dx:p.eye[0]-b.eye[0],dy:p.eye[1]-b.eye[1],zoom:size(p,b.hips)/(size(b,b.hips)||1e-3),pose:poseScore(b,p),edge:Math.min(b.eye[0],b.s[0][0],b.s[1][0])<.05||Math.max(b.eye[0],b.s[0][0],b.s[1][0])>2.95}}
// One order at a time. loose>1 keeps an aligned frame from flickering.
export function order(c,loose=1){
  const z=1+.2*loose,d=.24*loose;
  if(c.edge&&c.zoom>1/z&&Math.abs(c.dx)>.24)return c.dx>0?'left':'right'; // half out of the picture: turn first
  if(c.zoom>z)return'near';if(c.zoom<1/z)return'far';
  if(Math.abs(c.dx)>d&&Math.abs(c.dx)>=Math.abs(c.dy))return c.dx>0?'left':'right';
  if(Math.abs(c.dy)>d)return c.dy>0?'up':'down';
  if(Math.abs(c.dx)>d)return c.dx>0?'left':'right';
  return'ok'}
export function pick(b,poses,flip){const side=gaze(b);let best=null;
  const legs=Math.min(...b.vis.k)>.5&&Math.max(b.k[0][1],b.k[1][1])<3.95;
  for(const p0 of poses)for(const p of[p0,flip(p0)]){const c=compare(b,p);
    const cost=Math.abs(Math.log(c.zoom))*2+Math.hypot(c.dx,c.dy)*.6+(1-c.pose)*2.5+(check(b,p)?1.2:0)+((p.k[0][1]<4)===legs?0:1.5)+(side&&(p.eye[0]-1.5)*side>.2?.6:0);
    if(!best||cost<best.cost)best={cost,p}}
  return best.p}
// Best 3:4 crop of a photo W x H (pixels) around the person; lm in 0..1 of the whole photo.
export function crop(W,H,lm){
  const max=Math.min(W,H*.75),px=i=>[lm[i].x*W,lm[i].y*H],ok=i=>(lm[i].visibility??1)>.5;
  const eye=mid(px(2),px(5)),sh=mid(px(11),px(12)),unit=dist(eye,sh)||1,look=(px(0)[0]-mid(px(7),px(8))[0])/unit;
  const all=lm.map((_,i)=>i).filter(ok).map(px);let best=null;
  for(let f=1;f>=.45;f-=.05){const w=max*f,h=w/.75;
    for(const tx of[1/3,.5,2/3]){
      const x=Math.min(Math.max(eye[0]-tx*w,0),W-w),y=Math.min(Math.max(eye[1]-h/3,0),H-h);
      const ex=(eye[0]-x)/w,ey=(eye[1]-y)/h;
      let cost=Math.abs(ex-tx)*3+Math.abs(ey-1/3)*3+(tx===.5?.18:0)+(1-f)*.5;
      if(look<-.25&&tx<.5||look>.25&&tx>.5)cost+=.5;
      if(eye[1]-unit*.75<y)cost+=1.5; // cuts the head
      for(const[i,j]of[[25,26],[27,28],[23,24],[13,14],[15,16]])for(const k of[i,j]){if(!ok(k))continue;const p=px(k);
        if(Math.abs(p[1]-(y+h))<unit*.3&&y+h<H-2)cost+=.25;
        if((k>12&&k<17)&&(p[0]<x||p[0]>x+w))cost+=.3}
      if(unit/h>.3)cost+=1; // too tight
      if(all.length&&all.filter(p=>p[0]<x||p[0]>x+w).length>all.length*.2)cost+=.6;
      if(!best||cost<best.cost)best={cost,x,y,w,h}}}
  return best}
// Straight background edges that point at the person. img: RGBA of 144x192. Returns up to 2 lines {from,to} in frame units.
export function leading(img,b){
  const W=144,H=192,U=48,g=new Float32Array(W*H);for(let i=0;i<g.length;i++)g[i]=.3*img[i*4]+.59*img[i*4+1]+.11*img[i*4+2];
  const xs=[...b.s,...b.e,...b.h].map(p=>p[0]),x0=Math.min(...xs)-.25,x1=Math.max(...xs)+.25,top=b.eye[1]-.6;
  const A=60,R=2*Math.ceil(Math.hypot(W,H)),acc=new Uint16Array(A*R),sn=[],cs=[];for(let a=0;a<A;a++){sn.push(Math.sin(a*Math.PI/A));cs.push(Math.cos(a*Math.PI/A))}
  for(let y=2;y<H-2;y++)for(let x=2;x<W-2;x++){if(x/U>x0&&x/U<x1&&y/U>top)continue;const i=y*W+x;
    const gx=g[i+1]-g[i-1]+(g[i+W+1]-g[i+W-1]+g[i-W+1]-g[i-W-1])/2,gy=g[i+W]-g[i-W]+(g[i+W+1]-g[i-W+1]+g[i+W-1]-g[i-W-1])/2;
    if(gx*gx+gy*gy<1600)continue;let th=Math.atan2(gy,gx);if(th<0)th+=Math.PI;const a0=Math.round(th*A/Math.PI);
    for(let k=-1;k<2;k++){const a=(a0+k+A)%A;acc[a*R+Math.round(x*cs[a]+y*sn[a]+R/2)]++}}
  const cand=[],aim=[b.eye[0],b.eye[1]+.7];
  for(let a=0;a<A;a++)for(let r=0;r<R;r++){const n=acc[a*R+r];if(n<26)continue;const s=sn[a],c=cs[a];if(Math.abs(s)<.35)continue; // upright lines do not lead sideways
    const yAt=x=>(r-R/2-x*U*c)/s/U;
    for(const side of[-1,1]){const edge=side<0?0:3,stopX=side<0?x0-.05:x1+.05;if(Math.abs(stopX-edge)<.55)continue;
      const ya=yAt(edge),yb=yAt(stopX);if(Math.abs(yb-ya)<.13*Math.abs(stopX-edge)||ya<0||ya>4||yb<b.eye[1]-.5||yb>b.eye[1]+2.2)continue;
      cand.push({side,n:n*(1-Math.min(.5,Math.abs(yb-aim[1])*.25)),from:[edge,ya],to:[stopX,yb]})}}
  const out=[];for(const side of[-1,1]){const c=cand.filter(q=>q.side===side).sort((p,q)=>q.n-p.n)[0];if(c)out.push(c)}
  return out}

// Is the person really in the chosen pose? Returns '' when yes, or what to ask of them.
export function check(b,p){
  const sh=mid(...b.s),hip=mid(...b.h),torso=Math.max(dist(sh,hip),1e-3),knee=mid(...b.k),need=p.k[0][1]<4,wrists=[0,1].filter(i=>b.vis.w[i]>.4).map(i=>({w:b.w[i],h:b.h[i]}));
  if(need){
    if(Math.min(...b.vis.k)<.5||Math.min(...b.vis.h)<.5||knee[1]>4)return'q_feet';
    const seated=(knee[1]-hip[1])/torso<.6; // thighs point at the camera or sideways
    if(p.id==='sit')return seated?'':'q_down';
    if(seated)return'q_up';
    if(Math.min(...b.vis.a)<.4||Math.max(b.a[0][1],b.a[1][1])>4.02)return'q_feet';
    if(p.id==='walk')return Math.abs(b.a[0][0]-b.a[1][0])/torso>.32||Math.abs(b.a[0][1]-b.a[1][1])/torso>.18?'':'m_walk';
    return wrists.some(q=>q.w[1]<q.h[1]+.12*torso)?'':'m_stand'}
  if(p.id==='hair')return wrists.some(q=>dist(q.w,b.eye)<dist(b.eye,sh)*1.25)?'':'m_hair';
  if(p.id==='half')return wrists.some(q=>q.w[1]>sh[1]&&q.w[1]<hip[1]+.15*torso&&Math.abs(q.w[0]-sh[0])<.75*torso)?'':'m_half';
  return''}
// Phone attitude from a deviceorientation event, in degrees. pitch>0: the lens looks up. roll<0: phone turned clockwise.
export function attitude(beta,gamma,front){const D=Math.PI/180,x=-Math.cos(beta*D)*Math.sin(gamma*D),y=Math.sin(beta*D),z=Math.cos(beta*D)*Math.cos(gamma*D);
  const pitch=Math.asin(Math.max(-1,Math.min(1,front?z:-z)))/D,a=Math.atan2(x,y)/D;return{pitch,roll:Math.abs(z)>.8?null:((a+45)%90+90)%90-45}}
// About how far (metres) the eyes are above the lens. Assumes an adult and a normal phone lens (long side near 67 degrees).
const F=3.02;
export function rise(b,pitch){const d=(b.hips?.68:.23)*F/Math.max(size(b,b.hips),.05);return d*Math.tan(Math.max(-60,Math.min(60,pitch+Math.atan((2-b.eye[1])/F)*180/Math.PI))*Math.PI/180)}
export const HEIGHT={half:[.3,.3],hair:[.3,.3],sit:[.05,.3],stand:[.65,.35],walk:[.65,.35],face:[0,.25]}; // wanted rise, tolerance
// Find template t (w x h greys) inside image g (W x H greys): normalised cross-correlation.
export function find(g,W,H,t,w,h,x0=0,x1=W-w,y0=0,y1=H-h){let tm=0;for(const v of t)tm+=v;tm/=t.length;let tv=0;for(const v of t)tv+=(v-tm)**2;let best={s:-1};
  for(let y=Math.max(0,y0);y<=Math.min(H-h,y1);y++)for(let x=Math.max(0,x0);x<=Math.min(W-w,x1);x++){let a=0,b=0,c=0;
    for(let j=0,k=0;j<h;j++){let i=(y+j)*W+x;for(let q=0;q<w;q++,k++,i++){const v=g[i];a+=v;b+=v*v;c+=v*(t[k]-tm)}}
    const s=c/(Math.sqrt(Math.max(b-a*a/t.length,1e-6)*tv)||1);if(s>best.s)best={s,x,y}}
  return best}

// ---- The eight ways to arrange a picture ----
// Which way the face is turned: -1 left, 1 right, 0 towards the camera.
export function gaze(b){const l=(b.nose[0]-b.ears[0])/(dist(b.eye,mid(...b.s))||1);return l<-.25?-1:l>.25?1:0}
// Put a pose where the arrangement wants the person. Safe to apply twice.
export function arrange(p,comp){let x=p.eye[0],y=p.eye[1];
  if(['center','diagonal','symm','frame'].includes(comp))x=1.5;
  else if(p.id==='face'){if(x===1.5)x=2;y=1.36} // close-up: eyes on the upper line
  if(x===p.eye[0]&&y===p.eye[1])return p;const m=q=>[q[0]+x-p.eye[0],q[1]+y-p.eye[1]],o={id:p.id,eye:[x,y]};for(const k of'sewhka')o[k]=p[k].map(m);return o}
const span=b=>{const xs=[...b.s,...b.e,...b.h].map(p=>p[0]);return[Math.min(...xs)-.15,Math.max(...xs)+.15]};
// Left half against the mirrored right half, person left out. 1 = mirror image. Plain walls score 0. img: RGBA of 144x192.
export function symmetry(img,b){const N=24,M=32,g=new Float32Array(N*M);for(let y=0;y<192;y++)for(let x=0;x<144;x++){const i=(y*144+x)*4;g[(y/6|0)*N+(x/6|0)]+=(.3*img[i]+.59*img[i+1]+.11*img[i+2])/36}
  const[x0,x1]=span(b);let ab=0,aa=0,bb=0,n=0;
  for(let y=0;y<M;y++){const pr=[];for(let x=0;x<N/2;x++){const l=(x+.5)/8,r=3-l;if(y/8>b.eye[1]-.6&&(l>x0&&l<x1||r>x0&&r<x1))continue;pr.push([g[y*N+x],g[y*N+N-1-x]])}
    if(pr.length<3)continue;const m=pr.reduce((s,p)=>s+p[0]+p[1],0)/pr.length/2;for(const[u,v]of pr){ab+=(u-m)*(v-m);aa+=(u-m)**2;bb+=(v-m)**2;n++}}
  return n<60||(aa+bb)/2/n<60?0:ab/Math.sqrt(aa*bb||1)}
// A door, window or arch around the person: long upright edges on both sides, and an edge above. Frame units, or null.
export function doorway(img,b){const W=144,H=192,U=48,g=new Float32Array(W*H);for(let i=0;i<g.length;i++)g[i]=.3*img[i*4]+.59*img[i*4+1]+.11*img[i*4+2];
  const[px0,px1]=span(b),y0=Math.max(3,Math.round((b.eye[1]-.5)*U)),y1=Math.min(H-4,Math.round((b.eye[1]+1.7)*U));if(y1-y0<50)return null;
  const up=(x,y,s)=>{const i=y*W+x,q=(g[i+1]-g[i-1])*s;return q>18&&q>1.5*Math.abs(g[i+W]-g[i-W])},flat=(x,y,s)=>{const i=y*W+x;return(g[i+W]-g[i-W])*s>18}; // s: one side stays the darker one all along, unlike leaves
  const side=(from,to,d)=>{for(let x=from;d*(to-x)>=0;x+=d)for(const s of[-1,1]){let n=0;for(let y=y0;y<y1;y++)if(up(x,y,s)||up(x-1,y,s)||up(x+1,y,s))n++;if(n/(y1-y0)>.72)return x}return null};
  const l=side(Math.min(W-3,Math.floor(px0*U)),4,-1),r=side(Math.max(3,Math.ceil(px1*U)),W-5,1);if(l==null||r==null)return null;
  let top=null;for(let y=Math.max(3,Math.round((b.eye[1]-.35)*U));y>3&&top==null;y--)for(const s of[-1,1]){let n=0;for(let x=l+2;x<r-1;x++)if(flat(x,y,s)||flat(x,y-1,s)||flat(x,y+1,s))n++;if(n/(r-l-3)>.7)top=y}
  return{x0:l/U,x1:r/U,y0:top==null?null:top/U}}
const turn=(a,m,c)=>{const u=[a[0]-m[0],a[1]-m[1]],v=[c[0]-m[0],c[1]-m[1]];return Math.acos(Math.max(-1,Math.min(1,(u[0]*v[0]+u[1]*v[1])/((Math.hypot(...u)*Math.hypot(...v))||1))))*180/Math.PI};
// The clearest triangle the body makes: a bent arm, a bent leg, or legs apart. Three points or null.
export function triangle(b){const torso=dist(mid(...b.s),mid(...b.h))||1;let best=null;
  const add=(q,vis,lo,hi)=>{if(Math.min(...vis)<.5||q.some(p=>p[1]>4.05))return;const a=turn(...q),area=Math.abs((q[1][0]-q[0][0])*(q[2][1]-q[0][1])-(q[2][0]-q[0][0])*(q[1][1]-q[0][1]))/2/torso**2;if(a>lo&&a<hi&&area>.05&&(!best||area>best.area))best={area,q}};
  for(const i of[0,1]){add([b.s[i],b.e[i],b.w[i]],[b.vis.s[i],b.vis.e[i],b.vis.w[i]],25,125);add([b.h[i],b.k[i],b.a[i]],[b.vis.h[i],b.vis.k[i],b.vis.a[i]],25,125)}
  add([b.a[0],mid(...b.h),b.a[1]],[...b.vis.a,...b.vis.h],24,120);return best&&best.q}
// A slanting line made by the body: a leaning back, or a long slanting leg or arm. Two points or null.
export function slant(b){const sh=mid(...b.s),hip=mid(...b.h),torso=dist(sh,hip)||1,ok=(p,q)=>{const a=Math.atan2(Math.abs(p[0]-q[0]),Math.abs(p[1]-q[1]))*180/Math.PI;return a>22&&a<72};
  if(b.hips&&Math.atan2(Math.abs(sh[0]-hip[0]),Math.abs(sh[1]-hip[1]))>.3)return[sh,hip];
  for(const[x,y]of[['h','a'],['s','w'],['h','k']])for(const i of[0,1])if(b.vis[x][i]>.5&&b.vis[y][i]>.5&&b[y][i][1]<4&&dist(b[x][i],b[y][i])>.75*torso&&ok(b[x][i],b[y][i]))return[b[x][i],b[y][i]];
  return null}

// ---- Several people ----
const unit=b=>dist(b.eye,mid(...b.s))||1e-3;
export function group(bs){const xs=bs.flatMap(b=>[b.eye[0]-unit(b)*.6,b.eye[0]+unit(b)*.6,...b.s.map(p=>p[0])]),us=bs.map(unit),full=bs.every(b=>Math.min(...b.vis.a)>.5&&Math.max(b.a[0][1],b.a[1][1])<4.02);
  const g={x0:Math.min(...xs),x1:Math.max(...xs),top:Math.min(...bs.map(b=>b.eye[1]-unit(b)*.85)),low:full?Math.max(...bs.flatMap(b=>b.a.map(p=>p[1])))+.08:4,u:us.reduce((a,b)=>a+b)/us.length,full,
    eye:[0,bs.reduce((a,b)=>a+b.eye[1],0)/bs.length],s:bs.flatMap(b=>b.s),e:bs.flatMap(b=>b.e),h:bs.flatMap(b=>b.h)};
  g.eye[0]=(g.x0+g.x1)/2;return g}
export function compareGroup(g,n){const w=2.4/(g.x1-g.x0),z=g.full?Math.min(w,3.35/(g.low-g.top)):Math.min(w,(n<3?.56:n<5?.46:.38)/g.u);
  // Heads stay below the top edge; a whole group stands in the middle, half figures have their eyes on the upper line.
  const dy=g.full?2.05-(g.top+g.low)/2:Math.max(1.33-g.eye[1],.18-g.top);
  return{dx:1.5-g.eye[0],dy,zoom:z,pose:1,edge:g.x0<.02||g.x1>2.98}}
const heads=bs=>{const y=bs.map(b=>b.eye[1]),u=bs.reduce((a,b)=>a+unit(b),0)/bs.length;return(Math.max(...y)-Math.min(...y))/u};
// Does the group stand the way the guide shows? '' when yes, or what to ask of them.
export function checkGroup(id,bs){for(let i=1;i<bs.length;i++){const a=bs[i-1],b=bs[i],u=(unit(a)+unit(b))/2,gap=(Math.min(...b.s.map(p=>p[0]))-Math.max(...a.s.map(p=>p[0])))/u;
    if(b.eye[0]-a.eye[0]<.75*u&&Math.abs(b.eye[1]-a.eye[1])<.9*u)return'q_apart';if(gap>1.6&&b.eye[0]-a.eye[0]>3*u)return'q_close'}
  if(id==='facing')return gaze(bs[0])===1&&gaze(bs.at(-1))===-1?'':'m_facing';
  if(id==='level')return heads(bs)>.7?'':'m_level';
  if(id==='peak')return heads(bs)>.6?'':'m_peak';
  return''}
export function pickGroup(bs){return bs.length===2?['facing','level'].find(k=>!checkGroup(k,bs))??'side':checkGroup('peak',bs)?'row':'peak'}
export function headShape(bs){if(bs.length<3||heads(bs)<.5)return null;const s=[bs[0],bs.at(-1)],m=bs.slice(1,-1).sort((a,b)=>Math.abs(b.eye[1]-(s[0].eye[1]+s[1].eye[1])/2)-Math.abs(a.eye[1]-(s[0].eye[1]+s[1].eye[1])/2))[0];return[s[0].eye,m.eye,s[1].eye]}
// Best 3:4 crop that keeps everybody, or null when they do not fit. lms: landmark lists in 0..1 of the photo.
export function cropGroup(W,H,lms){let x0=1e9,x1=-1e9,y0=1e9,y1=-1e9,ey=0,cut=false;for(const lm of lms){const p=lm.map(q=>[q.x*W,q.y*H]),eye=mid(p[2],p[5]),u=dist(eye,mid(p[11],p[12]));ey+=eye[1]/lms.length;y0=Math.min(y0,eye[1]-u);
    p.forEach((q,i)=>{if((lm[i].visibility??1)<.5||q[1]>H)return;x0=Math.min(x0,q[0]-u*.35);x1=Math.max(x1,q[0]+u*.35);y1=Math.max(y1,q[1]+u*.3)})}
  x0=Math.max(0,x0);x1=Math.min(W,x1);y0=Math.max(0,y0);y1=Math.min(H,y1);const max=Math.min(W,H*.75);if(x1-x0>max)return null;
  const w=Math.min(max,Math.max((x1-x0)*1.12,(y1-y0)*.75*1.05)),h=w/.75,x=Math.min(Math.max((x0+x1-w)/2,0),W-w);let y=ey-h/3;y=Math.min(y,y0);if(y+h<y1)y=y1-h;return{x,y:Math.min(Math.max(y,0),H-h),w,h}}

// ---- Views and things ----
// What the picture holds. img: RGBA of 144x192. horizon: height of a long level edge. thing: box of what stands out. Frame units, or null.
export function scene(img){const W=144,H=192,I=new Float32Array((W+1)*(H+1)*3);
  for(let y=0;y<H;y++)for(let c=0;c<3;c++){let r=0;for(let x=0;x<W;x++){r+=img[(y*W+x)*4+c];I[((y+1)*(W+1)+x+1)*3+c]=I[(y*(W+1)+x+1)*3+c]+r}}
  const avg=(x,y,w,h,c)=>(I[((y+h)*(W+1)+x+w)*3+c]-I[(y*(W+1)+x+w)*3+c]-I[((y+h)*(W+1)+x)*3+c]+I[(y*(W+1)+x)*3+c])/(w*h);
  let horizon=null,best=0;
  for(let y=22;y<H-22;y+=2)for(const s of[-9,-6,-3,0,3,6,9]){let n=0,sum=0;const d=[0,0,0],v=[];
    for(let i=0;i<18;i++){const yy=Math.round(y+s*(i-8.5)/8.5);const q=[0,1,2].map(c=>avg(i*8,yy-8,8,7,c)-avg(i*8,yy+1,8,7,c));v.push(q);q.forEach((a,c)=>d[c]+=a/18)}
    const m=Math.hypot(...d);if(m<16)continue;for(const q of v)if((q[0]*d[0]+q[1]*d[1]+q[2]*d[2])/m>.4*m)n++;
    if(n<15)continue;const spread=Math.sqrt(v.reduce((a,q)=>a+(q[0]-d[0])**2+(q[1]-d[1])**2+(q[2]-d[2])**2,0)/18);if(spread>1.1*m)continue;sum=m*n/18;if(sum>best){best=sum;horizon=(y+.5)/48}}
  // What stands out: cells unlike anything along the edge of the picture.
  const N=24,M=32,cell=[],border=[];for(let y=0;y<M;y++)for(let x=0;x<N;x++){const q=[0,1,2].map(c=>avg(x*6,y*6,6,6,c)),l=.3*q[0]+.59*q[1]+.11*q[2],k=[l*.8,(q[0]-q[1])*1.1,(q[2]-(q[0]+q[1])/2)*.9];cell.push(k);if(x<1||y<1||x>N-2||y>M-2)border.push([k,x,y])}
  const sal=cell.map((k,i)=>{const x=i%N,y=i/N|0;const d=border.map(([b,bx,by])=>Math.hypot(k[0]-b[0],k[1]-b[1],k[2]-b[2])+.35*Math.hypot(x-bx,y-by)).sort((a,b)=>a-b);let s=0;for(let j=0;j<7;j++)s+=d[j];return s/7-.12*Math.min(x,y,N-1-x,M-1-y)*3});
  const top=[...sal].sort((a,b)=>b-a)[6],lim=Math.max(20,top*.42),seen=new Uint8Array(N*M);let thing=null,score=0;
  if(top>24)for(let i=0;i<N*M;i++){if(seen[i]||sal[i]<lim)continue;const st=[i];seen[i]=1;let n=0,s=0,sx=0,sy=0,a=N,b=0,c=M,d=0;
    while(st.length){const j=st.pop(),x=j%N,y=j/N|0;n++;s+=sal[j];sx+=x;sy+=y;a=Math.min(a,x);b=Math.max(b,x);c=Math.min(c,y);d=Math.max(d,y);
      for(const[ux,uy]of[[1,0],[-1,0],[0,1],[0,-1]]){const X=x+ux,Y=y+uy,k=Y*N+X;if(X<0||Y<0||X>=N||Y>=M||seen[k]||sal[k]<lim)continue;seen[k]=1;st.push(k)}}
    const w=b-a+1,h=d-c+1;if(n<8||n>N*M*.45||n/(w*h)<.3||w>N-2)continue;const e=s*(1-.5*Math.hypot(sx/n/N-.5,sy/n/M-.5));if(e>score){score=e;thing={x:(sx/n+.5)/8,y:(sy/n+.5)/8,w:w/8,h:h/8}}}
  return{horizon,thing}}
const near=(v,list,old)=>list.reduce((a,b)=>Math.abs(b-v)-(b===old?.25:0)<Math.abs(a-v)-(a===old?.25:0)?b:a);
// Where the view should move to. old: the target of the last look, kept when it is about as good.
export function aim(comp,{horizon,thing},old){
  if(comp==='horizon'){if(horizon==null)return null;const y=near(horizon,[4/3,8/3],old?.y),small=thing&&thing.w<1.2,x=small?near(thing.x,[1,2],old?.x):null;return{x,y,dx:small?x-thing.x:0,dy:y-horizon,zoom:1}}
  if(!thing)return null;const s=Math.max(thing.w/3,thing.h/4),big=s>.5,mid=comp==='center'||big&&thing.w>1.1,want=comp==='center'?.5:.3;
  const x=mid?1.5:near(thing.x,[1,2],old?.x),y=mid?2:thing.h>1.8?2:near(thing.y,[4/3,8/3],old?.y);
  return{x,y,dx:x-thing.x,dy:y-thing.y,zoom:s<want*.55?want/s:s>.88?.7:1}}

// ---- How good the picture is now, 0..100, and how many points each part still costs. Parts are 0..1; leave out what is unknown.
const WEIGHT={place:30,size:15,level:10,light:15,pose:20,comp:10};
export function score(p){let n=0,s=0;const lost={};for(const k in WEIGHT)if(p[k]!=null)n+=WEIGHT[k];
  for(const k in WEIGHT)if(p[k]!=null){const v=Math.max(0,Math.min(1,p[k]));s+=WEIGHT[k]*v;lost[k]=100*WEIGHT[k]*(1-v)/n}return{v:n?Math.min(98,100*s/n):0,lost}}
export const near1={place:(dx,dy)=>1-(Math.hypot(dx,dy)-.05)/1.35,size:z=>1-(Math.abs(Math.log(z))-.04)/1,level:r=>r==null?null:1-(Math.abs(r)-2)/13,
  light:(m,lo=.36,hi=.8)=>m<lo?1-(lo-m)/(lo-.04):m>hi?1-(m-hi)/(1.02-hi):1};
// 'back' when the person faces away from the camera. (The small model cannot tell a lowered head from a level one.)
export function head(b){const u=unit(b);if(b.s[0][0]-b.s[1][0]>.45*u)return'back';return''}
