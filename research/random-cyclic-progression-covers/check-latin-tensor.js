const r = (()=>{
let perm=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]], id=f=>perm.findIndex(g=>g.every((x,i)=>x===f[i]));
let mul=(a,b)=>id(perm[b].map(x=>perm[a][x])),inv=b=>perm.findIndex((_,x)=>mul(x,b)===0);
let D1=Array.from({length:6},(_,x)=>Array.from({length:6},(_,r)=>mul(x,r)));
let D2=D1.map((z,x)=>z.map((_,r)=>(x+r+(!(x%3)&&!(r%3)?3:0))%6));
return [D1,D2].map((D,j)=>{
let n=D.length, M=1<<n,id=(a,b,c,d)=>((a*n+b)*n+c)*n+d, W=Array(n**4).fill(0);
let fail=0,frac=0,tens=0,colour=0,spatial=0,point=0,pc=[0];
for(let h=1;h<M;h++)pc[h]=pc[h>>1]+(h&1);
for(let a=0;a<n;a++)for(let b=0;b<n;b++)for(let c=0;c<n;c++)for(let d=0;d<n;d++){
let wt=0;for(let x=0;x<n;x++)for(let y=0;y<n;y++)if(D[x][a]===D[y][b]&&D[y][c]===D[x][d])wt++;
if(!j&&wt!==(mul(mul(a,inv(b)),c)===d?n:0))fail++;if(wt>0&&wt<n)frac++;
W[id(a,b,c,d)]=wt;}
for(let a=0;a<n;a++)for(let b=0;b<n;b++)for(let c=0;c<n;c++)for(let h=0;h<4;h++){
let sum=0;for(let d=0;d<n;d++){let w=[a,b,c];w.splice(h,0,d);sum+=W[id(...w)]}tens++;if(sum!==n)fail++}
for(let U=0;U<M;U++){
let wit=Array(n).fill(0);for(let x=0;x<n;x++)for(let a=0;a<n;a++)if(U&(1<<a))wit[D[x][a]]|=1<<x;
for(let S=1;S<M-1;S++){
let A=Array(n).fill(0),B=Array(n*n).fill(0);
for(let R=S;;R=(R-1)&S){colour++;
for(let z=0;z<n;z++){let p=pc[wit[z]&(S^R)]&1?-1:1;A[z]+=p;
for(let x=0;x<n;x++)if(R&(1<<x))B[z*n+x]+=2*p}if(!R)break}
for(let z=0;z<n;z++){spatial++;let val=(S&wit[z])?0:1<<pc[S];if(A[z]!==val)fail++}
for(let x=0;x<n;x++)if(S&(1<<x))for(let r=0;r<n;r++)if(!(U&(1<<r))){
let z=D[x][r],val=(S&wit[z])?0:1<<pc[S];point++;if(B[z*n+x]!==val)fail++}
}}
return {model:j?'intercalate':'S3',frac,tens,colour,spatial,point,fail}})})();
console.log(JSON.stringify(r));
if (r.length!==2 || r.some(x=>x.fail!==0 || x.tens!==864 || x.spatial!==23808 || x.point!==35712) || r[1].frac!==192) process.exitCode=1;
