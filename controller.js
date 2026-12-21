// KINETIK Switchback | a capture-point controller for battle.training Armor.
// Standalone ES2023. The only inputs are the arena rules, map and current observation.
globalThis.controller = (() => {
  "use strict";
  const F = 65536, circle = 4096, rad = 2 * Math.PI / circle;
  const clamp = (v, a, b) => Math.max(a, Math.min(b,v));
  const angle = (x,y) => Math.round(Math.atan2(y,x)/rad) & (circle-1);
  const turn = (a,b) => ((b-a+6144) & 4095) - 2048;
  const distance = (a,b) => Math.hypot(a.x-b.x, a.y-b.y)/F;
  let map, rules, W, H, cost, objectives, middle, near, far, actors;
  const tile = p => (p.x>>16) + (p.y>>16)*W;
  const pathX = p => p%W+0.5;
  const pathY = p => ((p/W)|0)+0.5;

  function draft(h) {
    const pick = ['apc','mbt','apc','scout'];
    if (pick.every(k => h.draft.roster.includes(k)) &&
        pick.reduce((s,k)=>s+h.draft.costs[k],0)<=h.draft.budget) return pick;
    return h.draft.default;
  }

  // Reverse wave from each scoring zone. Buckets keep the map work in hello,
  // so even long bridge detours cost only a short lookahead during the game.
  function lanes(point) {
    const size = W*H;
    const next = new Int32Array(size).fill(-1);
    const score = new Int32Array(size).fill(1e8);
    const bins = [[]];
    const x = point.x/F, y = point.y/F, r = point.radius/F * 0.52;
    for (let j=Math.max(0,(y-r-1)|0); j<=y+r && j<H; j++) {
      for (let i=Math.max(0,(x-r-1)|0); i<=x+r && i<W; i++) {
        const a=i+j*W;
        if (!cost[a] || Math.hypot(i+0.5-x,j+0.5-y)>r) continue;
        score[a]=0;
        bins[0].push(a);
      }
    }
    for (let d=0; d<bins.length; d++) {
      const bin = bins[d];
      if (!bin) continue;
      for (let j=0;j<bin.length;j++) {
        const a=bin[j];
        if (score[a]!==d) continue;
        const col=a%W;
        for (let k=0;k<4;k++) {
          if ((k===0 && col===0) || (k===1 && col===W-1)) continue;
          const b=a+(k===0?-1:k===1?1:k===2?-W:W);
          if (!cost[b]) continue;
          const diff=map.heights[a]-map.heights[b];
          const value=d+cost[b]+(diff>14?3:diff>6?1:0);
          if (value>=score[b]) continue;
          score[b]=value;
          next[b]=a;
          (bins[value]||(bins[value]=[])).push(b);
        }
      }
    }
    return {point,next,score};
  }

  function hello(h) {
    map=h.map; rules=h.rules; W=map.width; H=map.height;
    cost=new Uint8Array(W*H);
    for (let i=0;i<cost.length;i++) {
      const v=rules.terrainSpeed[map.terrain[i]];
      cost[i]=v>0 ? Math.max(1,Math.round(3*F/v)) : 0;
    }
    objectives=h.objectives.map(lanes);
    middle=objectives.find(l=>l.point.x===W*F/2 && l.point.y===H*F/2);
    const [sx,sy]=map.spawns[h.side];
    const spawn=(sy|0)*W+(sx|0);
    const flanks=objectives.filter(l=>l!==middle).sort((a,b)=>a.score[spawn]-b.score[spawn]);
    near=flanks[0]||objectives[0];
    far=flanks[1]||near;
    actors=new Map();
    let apcs=0, scouts=0;
    for (const u of h.units) {
      let lane=middle||far;
      if (u.kind==='apc' && (apcs++>0 || !middle)) lane=near;
      if (u.kind==='scout') lane=(scouts++%2===0?far:near);
      actors.set(u.id,{lane,stuck:0,escape:0,sign:u.id%2===0?1:-1,last:0});
    }
  }

  // Check every crossed cell. The corner test forbids a diagonal squeeze.
  function clear(x,y,u,v) {
    let i=Math.floor(x),j=Math.floor(y);
    const a=Math.floor(u), b=Math.floor(v);
    const dx=u-x,dy=v-y,sx=Math.sign(dx),sy=Math.sign(dy);
    const ix=dx===0?Infinity:1/Math.abs(dx),iy=dy===0?Infinity:1/Math.abs(dy);
    let tx=dx===0?Infinity:(i+(sx>0?1:0)-x)/dx;
    let ty=dy===0?Infinity:(j+(sy>0?1:0)-y)/dy;
    for (let n=0;n<32;n++) {
      if (i<0||j<0||i>=W||j>=H||!cost[i+W*j]) return false;
      if (i===a && j===b) return true;
      if (Math.abs(tx-ty)<1e-7) {
        if (!cost[i+sx+W*j]||!cost[i+W*(j+sy)])return false;
        i+=sx; j+=sy; tx+=ix; ty+=iy;
      } else if (tx<ty) { i+=sx; tx+=ix; }
      else { j+=sy; ty+=iy; }
    }
    return false;
  }

  function waypoint(u,lane) {
    const x=u.x/F,y=u.y/F;
    let i=tile(u);
    let nx=x,ny=y;
    for(let k=0;k<11;k++){
      i=lane.next[i];
      if (i<0) break;
      const px=pathX(i),py=pathY(i);
      if (k>0&&!clear(x,y,px,py)) break;
      nx=px;ny=py;
    }
    return {dx:nx-x,dy:ny-y};
  }

  function drive(o,u,m,order,opponent) {
    const spec=rules.units[u.kind], lane=m.lane;
    const p=lane.point;
    const inside=distance(u,p)<p.radius/F-0.42;
    const here=tile(u);
    let {dx,dy}=inside?{dx:0,dy:0}:waypoint(u,lane);
    if (!inside && lane.score[here]===1e8) {
      const fallback=objectives.find(l=>l.score[here]<1e8);
      if(fallback)m.lane=fallback;
    }
    const travel=Math.hypot(dx,dy);
    let face=angle(dx,dy), speed=0;
    if (inside) {
      const towards=opponent || (lane===near ? middle?.point||far.point : far.point);
      face=angle(towards.x-u.x,towards.y-u.y);
    } else if (travel>0.04) {
      const error=Math.abs(turn(u.heading,face));
      const braking=(u.speed/F)*(Math.abs(u.speed)/(4*spec.accel));
      speed=error>535?0:error>290?0.32:travel<Math.max(1.3,braking+0.65)?0.4:1;
      if (!clear(u.x/F,u.y/F,u.x/F+1.1*Math.cos(u.heading*rad),u.y/F+1.1*Math.sin(u.heading*rad)))
        speed=error>100?0:Math.min(speed,0.38);
    }
    // Release mutual blocks, then rejoin the closest lane from the new tile.
    m.stuck=u.blocked&&!inside?m.stuck+1:0;
    if (m.stuck>=4&&m.escape<=0) {
      m.escape=12+(u.id%3)*4;
      m.sign=-m.sign;
      m.stuck=0;
    }
    if (m.escape>0) {
      m.escape--;
      speed=-0.72;
      face=(u.heading+m.sign*112)&4095;
    }
    order.throttle=Math.round(speed*F);
    order.steer=Math.round(clamp(turn(u.heading,face)/spec.turnRate,-1,1)*F);
  }

  function play(o,u,m,order) {
    const spec=rules.units[u.kind],g=spec.gun;
    let choice=null,value=-1e6;
    for(const c of o.contacts){
      if (c.kind==='drone' && g.antiAir===false)continue;
      const dist=distance(u,c), range=g.maxRange/F;
      const threatening=distance(c,m.lane.point)<m.lane.point.radius/F+1;
      const priority=(dist<=range?100:0)+(threatening?18:0)+(c.kind==='mbt'?13:c.kind==='apc'?10:0)
          +(1-c.hpFrac/F)*20+(c.id===m.last?4:0)-dist;
      if(priority>value){value=priority;choice=c;}
    }
    if(!choice){
      const p=m.lane.point;
      order.turret=distance(u,p)>p.radius/F?angle(p.x-u.x,p.y-u.y):u.heading;
      return null;
    }
    const c=choice;
    m.last=c.id;
    const dt=distance(u,c)*F/g.shellSpeed;
    const x=clamp(Math.round(c.x+dt*c.speed*Math.cos(c.heading*rad)),0,W*F-1);
    const y=clamp(Math.round(c.y+dt*c.speed*Math.sin(c.heading*rad)),0,H*F-1);
    const dx=(x-u.x)/F,dy=(y-u.y)/F, len=dx*dx+dy*dy;
    order.aimAt=[x,y];
    if(u.reload>0||u.ammo===0||len>(g.maxRange/F)**2||len<0.1)return c;
    if(Math.abs(turn(u.turret,angle(dx,dy)))>spec.turretRate+g.aimTolerance)return c;
    for(const ally of o.units){
      if(!ally.alive||ally.id===u.id)continue;
      const ax=(ally.x-u.x)/F,ay=(ally.y-u.y)/F;
      const t=(ax*dx+ay*dy)/len;
      if(t>0&&t<1 && Math.hypot(ax-dx*t,ay-dy*t)<rules.units[ally.kind].radius/F+0.17)return c;
    }
    order.fire=[x,y];
    return c;
  }

  function tick(o) {
    if(!o.canMove)return {units:[]};
    const units=[];
    for(const u of o.units){
      if(!u.alive)continue;
      const order={id:u.id},actor=actors.get(u.id);
      const contact=play(o,u,actor,order);
      drive(o,u,actor,order,contact);
      units.push(order);
    }
    return {units};
  }
  return {draft,hello,tick};
})();
