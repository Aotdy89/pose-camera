// The large pose engine is kept after the first visit; everything else comes from the network first, so updates show at once.
const C='posecam-v1';
self.addEventListener('install',()=>self.skipWaiting());
self.addEventListener('activate',e=>e.waitUntil(caches.keys().then(k=>Promise.all(k.filter(x=>x.startsWith('posecam-')&&x!==C).map(x=>caches.delete(x)))).then(()=>self.clients.claim())));
self.addEventListener('fetch',e=>{const u=new URL(e.request.url);if(e.request.method!=='GET'||u.origin!==location.origin)return;
  const net=()=>fetch(e.request).then(r=>{if(r.ok){const c=r.clone();e.waitUntil(caches.open(C).then(x=>x.put(e.request,c)))}return r});
  e.respondWith(u.pathname.includes('/lib/')?caches.match(e.request).then(r=>r||net()):net().catch(()=>caches.match(e.request)))});
