// Exact Laurent-polynomial replay of the finite Schäffer grid certificate.
// Run with Node.js. This checks only the 2,701 finite arithmetic comparisons,
// not the interpolation, second variation, or global geodesic argument.
const coeff=[[0,1,-6249],[0,2,631],[0,3,9594],[0,4,-6558],[1,0,-33318],[1,1,73021],[1,2,-20151],[1,3,-25018],[2,0,169303],[2,1,-268088],[2,2,69638],[3,0,-418243],[3,1,398904],[3,2,-67179],[4,0,551241],[4,1,-215909],[5,0,-372659],[6,0,101677]];
const N=72n;
function calc(i,j) {
const d=N*N+i*i,e=d+j*j,D=4n*e*e*d,DR=2n*D*D,DT=D**3n,M=1000n*DR**6n*DT**4n;
const p0=[0,[0n,0n]],constP=x=>[0,[x,0n]],one=constP(1n);
function scale(p,k){return [p[0],p[1].map(x=>x*k)];}
function add(p,q){let n=Math.max(p[0],q[0]),r=Array(4*n+2).fill(0n);for(let P of [p,q]){let off=2*(n-P[0]);for(let k=0;k<P[1].length;k++)r[k+off]+=P[1][k];}return [n,r];}
function mul(p,q){let n=p[0]+q[0],r=Array(4*n+2).fill(0n),P=p[1],Q=q[1];for(let a=0;a<P.length;a+=2){if(!P[a]&&!P[a+1])continue; for(let b=0;b<Q.length;b+=2){if(!Q[b]&&!Q[b+1])continue;r[a+b]+=P[a]*Q[b]-e*P[a+1]*Q[b+1];r[a+b+1]+=P[a]*Q[b+1]+P[a+1]*Q[b];}}return [n,r];}
let a=[i,-N,0n],b=[j*N,j*i,-d],c=[N,i,j],X=a.map((v,k)=>[1,[v*e,b[k],0n,0n,v*e,-b[k]]]);
let sq=X.map(x=>mul(x,x)),dsq=X.map((x,k)=>scale(x,4n*c[k]));
let R=constP(-D*D),Rp=p0;
for(let k=0;k<3;k++){R=add(R,scale(mul(sq[k],sq[k]),3n));Rp=add(Rp,scale(mul(sq[k],dsq[k]),6n));}
let T=scale(mul(mul(sq[0],sq[1]),sq[2]),27n),Tp=p0;for(let k=0;k<3;k++)Tp=add(Tp,scale(mul(mul(dsq[k],sq[(k+1)%3]),sq[(k+2)%3]),27n));
function powers(p,n){let r=[one];for(let k=0;k<n;k++)r.push(mul(r.at(-1),p));return r;}
let rr=powers(R,6),tt=powers(T,4),F=p0,A=p0;
for(let [s,t,c] of coeff){let fac=BigInt(c)*DR**BigInt(6-s)*DT**BigInt(4-t);F=add(F,scale(mul(rr[s],tt[t]),fac));if(s)A=add(A,scale(mul(mul(rr[s-1],Rp),tt[t]),fac*BigInt(s)));if(t)A=add(A,scale(mul(mul(rr[s],tt[t-1]),Tp),fac*BigInt(t)));}
const W=4n*12n*20n*28n*36n*44n;
let q=0n;
for(let m=3;m<=24;m++){let P=m%2?A:F;let idx=2*(P[0]+m);if(idx>=P[1].length)continue;let x=P[1][idx],y=P[1][idx+1],z=BigInt(m),w=[3n*z*z*W/2n,-(z-1n)*(W/(2n*(z+1n))),(4n-z*z)*W/2n,-(z+1n)*(W/(2n*(z-1n)))][m%4];if(m%2 && (W%(2n*(m%4===1?z+1n:z-1n))))throw 'denom';q+=4n*(x*x+e*y*y)*w*(m%2?d*e:1n);}
return [q,W*M*M];
}
let min,max,lo,hi;
for(let i=0;i<=72;i++)for(let j=0;j<=i;j++){
  const [p,q]=calc(BigInt(i),BigInt(j));
  if(4n*p<=q||2n*p>=3n*q)throw Error(i+","+j);
  if(!min||p*min[1]<min[0]*q){min=[p,q];lo=[i,j];}
  if(!max||p*max[1]>max[0]*q){max=[p,q];hi=[i,j];}
}
console.log({lo,hi,passes:2701});
