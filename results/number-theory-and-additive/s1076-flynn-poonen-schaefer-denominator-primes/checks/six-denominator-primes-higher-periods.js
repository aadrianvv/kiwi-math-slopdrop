function row(p) {
 const o=new Map;
 for(let c=0;c<p;c++)for(let x=0;x<p;x++){
 let z=x,u=1,m=0;do {u=u*(2*z)%p;z=(z*z-c+p)%p;m++;}while(z!==x&&m<p);
 if(z!==x)continue;
 let ns=[m]; if(u){let r=1,w=u;while(w!==1){w=w*u%p;r++;}ns.push(m*r);if(p===3)ns.push(3*m*r);}
 for(let n of ns){if(!o.has(n))o.set(n,[]);o.get(n).push([c,x,m]);}
 }return o;
}
const P=[3,5,7,11,13,17,19,23,29,31],tables=P.map(row);
const survivors=[];
for(let n=7;n<=66;n++){
 const bad=P.filter((_,i)=>!tables[i].has(n));
 if(bad.length<=5)survivors.push([n,bad]);
}
if(JSON.stringify(survivors)!=='[[8,[3,7,11,19,23]]]')throw Error('sieve');
const n=8,p=5,pairs=[];
for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)pairs.push([i,j]);
let V=new Set([0]);
for(let k=0;k<256;k+=2){
 let w=Array.from({length:8},(_,i)=>(k>>i)&1);
 if([1,2,4].some(d=>w.every((x,j)=>x===w[(j+d)%8])))continue;
 let v=0;
 for(let [i,j] of pairs){
  let u=-1;
  if(w[i]!==w[j]){let t=1;while(w[(i+t)%8]===w[(j+t)%8])t++;u=t-1;}
  v=2*v+(u&1);
 }
 V.add(v);
}
let H=new Set;
for(let a of V)for(let b of V)H.add(a^b);
if(V.size!==121||H.size!==7201)throw Error('alphabet');
let tests=[];
for(let [c,x,m] of row(p).get(n)??[]){
 let z=x;
 let f=Array.from({length:n},()=>{let t=z;z=(z*z-c+p)%p;return t;});
 let a=pairs.map(([i,j])=>(f[i]+f[j])%p);
 if(a.includes(0))continue;
 let v=a.reduce((s,x)=>2*s+Number(x===2||x===3),0);
 if([...H].some(x=>H.has(x^v)))throw Error('compatibility');
 tests.push([c,x,m,v]);
}
if(tests.length!==2)throw Error('targets');
console.log(survivors,V.size,H.size,tests);
