// Exact root-orbit Hall certificates for the six exceptional types. Run with Node.js.
function add([a,b],[c,d]){return [a+c,b+d];}
function mul([a,b],[c,d]){return [a*c+b*d,a*d+b*c+b*d];}
function sign([a,b]){let A=2*a+b,B=b; if(!A)return Math.sign(B);if(!B||Math.sign(A)===Math.sign(B))return Math.sign(A);return A*A>5*B*B?Math.sign(A):Math.sign(B);}
function verify(kind,n){
const C=Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>[i===j?2:0,0]));
function edge(i,j,x,y=x){C[i][j]=x;C[j][i]=y;}
if(kind==="H"){edge(0,1,[0,-1]);for(let i=1;i<n-1;i++)edge(i,i+1,[-1,0]);}
if(kind==="E"){for(let i=0;i<n-2;i++)edge(i,i+1,[-1,0]);edge(2,n-1,[-1,0]);}
if(kind==="F"){edge(0,1,[-1,0]);edge(1,2,[-1,0],[-2,0]);edge(2,3,[-1,0]);}
const pair=(v,i)=>v.reduce((s,x,j)=>add(s,mul(C[i][j],x)),[0,0]);
const refl=(v,i)=>{const a=pair(v,i),w=v.slice();w[i]=add(w[i],a.map(x=>-x));return w;};
const key=v=>v.flat().join(",");
const vs=[Array.from({length:n},(_,i)=>[i===0?1:0,0])],keys=new Map([[key(vs[0]),0]]);
for(let j=0;j<vs.length;j++)for(let i=0;i<n;i++){const w=refl(vs[j],i),k=key(w);if(!keys.has(k)){keys.set(k,vs.length);vs.push(w);}}
const edges=vs.map(v=>Array.from({length:n},(_,i)=>keys.get(key(refl(v,i)))));
const dom=vs.map((v,k)=>[v,k]).filter(([v,k])=>Array.from({length:n},(_,i)=>sign(pair(v,i))).every(a=>a>=0));
if(dom.length!==1)throw Error("dominant");
const dist=Array(vs.length).fill(-1),Q=[dom[0][1]];dist[Q[0]]=0;
for(let i=0;i<Q.length;i++)for(const w of edges[Q[i]])if(dist[w]<0){dist[w]=dist[Q[i]]+1;Q.push(w);}
const lev=Array.from({length:Math.max(...dist)+1},()=>[]);
for(let j=0;j<vs.length;j++)lev[dist[j]].push(j);
const middle=(lev.length/2)-1;
if(!Number.isInteger(middle))throw Error("even rank");
for(let j=0;j<vs.length;j++){
 const pos=vs[j].every(x=>sign(x)>=0),nidx=keys.get(key(vs[j].map(x=>x.map(a=>-a))));
 if(pos!==(dist[j]<=middle)||dist[nidx]!==2*middle+1-dist[j])throw Error("positivity");
 if(dist[j]===middle&&!edges[j].includes(nidx))throw Error("seam");
}
const counts=[];
for(let j=0;j<middle;j++){
 const used=new Map;
 function find(v,seen){for(const w of edges[v])if(dist[w]===j+1&&!seen.has(w)){seen.add(w);if(!used.has(w)||find(used.get(w),seen)){used.set(w,v);return true;}} return false;}
 for(const v of lev[j])if(!find(v,new Set))throw Error("failed Hall "+kind+n+" "+j);
 counts.push(used.size);
}
return {kind,n,size:vs.length,rank:lev.length-1,theta:dom[0][0],I:Array.from({length:n},(_,i)=>i).filter(i=>sign(pair(dom[0][0],i))===0),lowWidths:lev.slice(0,middle+1).map(s=>s.length),counts};
}
const expected=[["H",3,30,13,"0,2"],["H",4,120,45,"0,1,2"],["E",6,72,21,"0,1,2,3,4"],["E",7,126,33,"1,2,3,4,5,6"],["E",8,240,57,"0,1,2,3,4,5,7"],["F",4,24,15,"1,2,3"]];
for(const [a,n,size,rank,I] of expected){const info=verify(a,n);if(info.size!==size||info.rank!==rank||String(info.I)!==I)throw Error("root datum mismatch");console.log(info);}
