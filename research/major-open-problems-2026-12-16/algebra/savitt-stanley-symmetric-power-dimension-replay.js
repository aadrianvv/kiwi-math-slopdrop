// Node.js replay: Savitt–Stanley exact conductor decomposition through n = 34.
const D0=[1,1,2,3,5,7,11,13,19,23,29,35,45,51,62,69,79,90,106,118,134,146,161,176,195,212,233,255,277,293,315,337,370,395,421];
function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b)[a,b]=[b,a%b];return a}
function primitive(row){let g=0n;for(const x of row)g=gcd(g,x);return g>1n?row.map(x=>x/g):row}
function mulFactor(p,j){const q=Array(p.length+j).fill(0n);for(let i=0;i<p.length;i++){q[i]+=p[i];q[i+j]-=p[i]}return q}
function divide1(p,j){const q=Array(p.length-j).fill(0n);for(let i=0;i<q.length;i++)q[i]=p[i]+(i>=j?q[i-j]:0n);if(p.some((v,i)=>v!==(q[i]??0n)-(q[i-j]??0n)))throw Error('nonexact divide');return q}
function longdiv(p,m){p=p.slice();const d=m.length-1, q=Array(Math.max(0,p.length-d)).fill(0n);for(let i=q.length-1;i>=0;i--){q[i]=p[i+d];for(let k=0;k<=d;k++)p[i+k]-=q[i]*m[k]}p.length=Math.min(p.length,d);while(p.length<d)p.push(0n);return[q,p]}
const Phi=[null];
for(let j=1;j<=34;j++){let p=Array(j+1).fill(0n);p[0]=-1n;p[j]=1n;for(let d=1;d<j;d++)if(j%d===0){const [q,r]=longdiv(p,Phi[d]);if(r.some(z=>z!==0n))throw Error('circ');p=q}Phi[j]=p}
function* parts(s,m=s){if(s===0){yield [];return}for(let k=Math.min(s,m);k>=1;k--)for(const p of parts(s-k,k))yield [k,...p]}
const P=[[1n]], B=[[P[0]]];
for(let s=1;s<=16;s++){P[s]=mulFactor(P[s-1],s);B[s]=Array.from(parts(s),p=>p.reduce(divide1,P[s]));}
function evalrank(j,s){const m=Phi[j], d=m.length-1, piv=Array(d);let rank=0;for(const p of B[s]){let v=longdiv(p,m)[1];for(let i=0;i<d;i++){if(v[i]===0n)continue;if(!piv[i]){piv[i]=primitive(v);rank++;break}let w=piv[i], t=w[i], a=v[i];v=primitive(v.map((x,k)=>t*x-a*w[k]));}if(rank===d)break}return rank}
const out=[];
for(let n=1;n<=34;n++){let a=n*(n-1)/2+1;for(let j=2;j<=n;j++)a-=Phi[j].length-1-evalrank(j,n%j);if(a!==D0[n])throw Error('n='+n+', result='+a);out.push(a)}
console.log(out.join(','));
