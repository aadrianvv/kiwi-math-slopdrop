const pop=x=>{let k=0;while(x){x&=x-1;k++;}return k;}
function ring(bs) {
  const a=bs.length, nb=Array.from({length:a},()=>[]), S=[], tag=[];
  function make(ns,name){const t=S.length;S.push(ns);tag.push(name);for(const j of ns)nb[j].push(t);}
  for(let i=0;i<a;i++){for(let j=0;j<bs[i]-5;j++)make([i],`t${i}_${j}`);make([i,(i+1)%a],`w${i}`);}
  // nb[i] in linear ring order, but reorder for i=0 so former w_{a-1} first
  nb[0].unshift(nb[0].pop());
  const m=S.length, gap=(u,v)=>{const j=Math.abs(u-v);return Math.min(j,m-j);};
  const E=[], ix=Array.from({length:m},()=>Array(m).fill(-1));
  for(let u=0;u<m;u++)for(let v=u+1;v<m;v++)if(gap(u,v)>=4){ix[u][v]=ix[v][u]=E.length;E.push([u,v]);}
  const eb=E.map((_,j)=>1n<<BigInt(j)), conflict=E.map(([u,v],k)=>E.reduce((z,[x,y],j)=>{
    if(k===j)return z|eb[j];const cross=x!==u&&x!==v&&y!==u&&y!==v&&((x>u&&x<v)!==(y>u&&y<v));return cross?z|eb[j]:z;
  },0n));
  const Cs=[];
  for(let i=0;i<a;i++){
    const b=bs[i], ys=nb[i], Xm=((1<<a)-1)&~((1<<i)|(1<<((i+a-1)%a))|(1<<((i+1)%a))), xadj=[1<<((i+a-2)%a),1<<((i+2)%a)];
    // a source private x sees y at distance 2 if a neighbor inner source reference sees y,
    // or an original ring neighbor of y sees x; all other such two-steps arise via chords.
    const yd=ys.map(y=>{
      let fixed=0;for(let x=0;x<a;x++)if(Xm&(1<<x)){
        if(S[y].some(j=>[(x+a-1)%a,(x+1)%a].includes(j))||nb[x].some(z=>gap(y,z)===1))fixed|=1<<x;
      }
      const opt=new Map();
      for(let z=0;z<m;z++)if(ix[y][z]>=0){const k=ix[y][z], add=S[z].reduce((o,x)=>o|(1<<x),0)&Xm;if(add)opt.set(k,add);}
      return {fixed,opt};
    });
    for(let hi=0;hi<(1<<ys.length);hi++)for(let c=0;c<4;c++){
      if((hi&1)&&!(c&1))continue;if((hi&(1<<(ys.length-1)))&&!(c&2))continue;
      const num=a*b-4*b-3*a+(a-b)*pop(c)+a*pop(hi);
      if(num<=0)continue;const T=Math.floor((num+b-1)/b);
      let fixed=(c&1?xadj[0]:0)|(c&2?xadj[1]:0);const opts=new Map();
      for(let y=0;y<ys.length;y++)if(hi&(1<<y)){
        fixed|=yd[y].fixed;for(const [k,d] of yd[y].opt)opts.set(k,(opts.get(k)??0)|d);
      }
      if(pop(fixed)>=T)continue;const options=[...opts].map(([k,add])=>[k,add&~fixed]).filter(([k,add])=>add);
      Cs.push({i,hi,c,T,fixed,options});
    }
  }
  return {E,eb,conflict,Cs,tag};
}
function solve(bs){
  const {E,eb,conflict,Cs,tag}=ring(bs);let count=0;
  function rec(available,selected){
    count++;
    let best=null, kbest=Number.MAX_SAFE_INTEGER;
    for(const {T,fixed,options} of Cs){
      let mask=fixed;
      for(const [k,add] of options)if(selected&eb[k])mask|=add;
      if(pop(mask)>=T)continue;
      let possible=mask;const list=[];
      for(const [k,add] of options)if((available&eb[k])&&(add&~mask)){possible|=add;list.push(k);}
      if(pop(possible)<T)return null;
      if(list.length<kbest){kbest=list.length;best=list;}
    }
    if(!best)return selected;
    for(const k of best){const r=rec(available&~conflict[k],selected|eb[k]);if(r!==null)return r;available&=~eb[k];}
    return null;
  }
  const z=rec((1n<<BigInt(E.length))-1n,0n);
  return {bs, count, value:z===null?null:E.filter((_,k)=>z&eb[k]).map(([u,v])=>[tag[u],tag[v]])};
}
function patterns(a,max) {
 const out=[]; const rec=(bs)=>{
   if(bs.length<a){for(let b=5;b<=max;b++)rec([...bs,b]);return;}
   const name=bs.join(',');let s=name;for(const v of [bs,[...bs].reverse()])for(let i=0;i<a;i++){const w=v.slice(i).concat(v.slice(0,i)).join(',');if(w<s)s=w;}
   if(name===s)out.push(bs);
 };rec([]);return out;
}
function campaign(){
 const res={};for(const [a,hi] of [[10,5],[9,5],[8,6],[7,7]]){const pp=patterns(a,hi),good=[],bad=[];for(const p of pp){const s=solve(p);(s.value===null?bad:good).push(s);}res[a]={cnts:[pp.length,good.length,bad.length],calls:[...good,...bad].reduce((s,x)=>s+x.count,0),good,bad:bad.sort((x,y)=>y.count-x.count).slice(0,2)};}return res;
}

const expected={7:[198,1478],8:[30,166],9:[1,3],10:[1,4]};
for(const [a,s] of Object.entries(campaign())){
  const [total,pass]=s.cnts;
  if(pass!==0||total!==expected[a][0]||s.calls!==expected[a][1])throw Error(JSON.stringify({a,s}));
  console.log(a,total,pass,s.calls);
}
