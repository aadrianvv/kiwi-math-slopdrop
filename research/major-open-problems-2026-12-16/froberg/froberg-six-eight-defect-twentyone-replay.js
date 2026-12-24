// Exact modular replay for eight generators of degree 23 in six variables.
// Output the normalized 21-by-21 pairing matrix determinant modulo 1009.
// Uses straightforward polynomial multiplication; can take a few minutes.

function rank2(k=7,p=1009){
const n=6,d=3*k+2,t=8*k+4,s=5*k+2,qa=7,aa=3,u=qa*aa,W=20,Z=u+1,L=(W+1)*Z,b=t-2-u,M=s+1-u,N=d-3,
  w0=s-2-M,nodes=Array.from({length:8},(_,i)=>i);
const U=u; const R=x=>((x%p)+p)%p;
function pow(x,e){let y=1;x=R(x);for(;e;e>>=1,x=x*x%p) if(e&1)y=y*x%p;return y;}
const inv=x=>{if(R(x)===0)throw Error('nonunit'); return pow(x,p-2)};
let fact=[1];for(let j=1;j<=t+u+4;j++)fact.push(fact.at(-1)*j%p);
function choose(n,k){if(k<0||k>n)return 0;let r=1;for(let i=1;i<=k;i++)r=r*(n-i+1)%p*inv(i)%p;return r;}
function linprod(A,r){let o=Array(A.length+1).fill(0);for(let i=0;i<A.length;i++){o[i]=R(o[i]-A[i]*r);o[i+1]=R(o[i+1]+A[i])}return o;}
function wm(A,B,D=W){const C=Array(Math.min(D+1,A.length+B.length-1)).fill(0);for(let i=0;i<A.length;i++)for(let j=0;j<B.length&&i+j<C.length;j++)C[i+j]=R(C[i+j]+A[i]*B[j]);return C;}
function wplus(A,B,k=1){return Array.from({length:Math.max(A.length,B.length)},(_,i)=>R((A[i]??0)+k*(B[i]??0)));}
function tripleW(A,B){return [wm(A[0],B[0]),wplus(wm(A[0],B[1]),wm(A[1],B[0])),wplus(wplus(wm(A[0],B[2]),wm(A[1],B[1])),wm(A[2],B[0]))];}
function sinv([x,y,z]){const v=inv(x);return [v,R(-y*v*v),R(y*y*v%p*v*v-z*v*v)];}
function sm([a,b,c],[d,e,f]){return [R(a*d),R(a*e+b*d),R(a*f+b*e+c*d)];}
const lag=Array.from({length:6},(_,j)=>{
let A=[1], den=1;
for(let i=0;i<6;i++)if(i!==j){A=linprod(A,nodes[i+1]);den=R(den*(nodes[j+1]-nodes[i+1]));}
return A.map(x=>R(x*inv(den)));
});
const dirs=[];
for(let i=1;i<=5;i++)dirs.push([i]);
for(let i=1;i<=5;i++)for(let j=i+1;j<=5;j++)dirs.push([i,j]);
function chart(dir){
 const zz=nodes.map(r=>[r,0,0]), es=Array(7).fill(null), g=Array.from({length:6},()=>[[0],[0],[0]]);
 const nu=lag.map(a=>R(dir.reduce((sum,h)=>sum+a[h],0)*inv(a[0])));
 for(let j=1;j<=6;j++){
 const z=nodes[j],z1=R(-z*(7-z)*inv(7)*(nu[j-1]-nu[0]));zz[j]=[z,z1,R(z1*z1*inv(z)-nu[0]*z1)];
 }
 for(let j=1;j<=6;j++){
 let nom=[[1],[0],[0]],den=[1,0,0];
 for(let i=1;i<=6;i++)if(i!==j){
  const [z,z1,z2]=zz[i];
  nom=tripleW(nom,[[R(-z),1],[R(-z1)],[R(-z2)]]);
  den=sm(den,[7-z,R(-z1),R(-z2)]);
 }
 const bet=lag[j-1].reduce((r,x,i)=>R(r+x*pow(7,i)),0);
 nom=tripleW(nom,sinv(den).map(x=>[x*bet%p]));
 for(let i=0;i<6;i++)for(let a=0;a<3;a++)g[i][a]=wplus(g[i][a],nom[a],pow(j,i));
 }
 const norm=sinv(g[0].map(x=>x[0]));
 for(let i=0;i<6;i++)g[i]=tripleW(g[i],norm.map(x=>[x]));
 let f1=Array(W+1).fill(0),f2=Array(W+1).fill(0);
 for(let i=1;i<=7;i++){const [z,z1,z2]=zz[i];for(let w=1;w<=W;w++){
 f1[w]=R(f1[w]-(s+1)*z1*pow(inv(z),w+1));
 f2[w]=R(f2[w]-(s+1)*(z2*pow(inv(z),w+1)-(w+1)*inv(2)%p*z1*z1*pow(inv(z),w+2)));
 }}
 const ff=[ [1], [0,...f1], [0,0,...wplus(f2,wm(f1,f1),inv(2))] ];
 const l0=[g[0][0],[0,...g[0][1]],[0,0,...g[0][2]]];
 let f=l0;
 for(let h=1;h<u;h++)f=tripleW(f,l0);
 f=tripleW(f,ff);
 return {g,f};
}
const charts=dirs.map(chart);
let F=[1];for(let i=1;i<=7;i++)F=wm(F,Array(W+1).fill(0).map((_,m)=>R(choose(s+m,m)*pow(inv(nodes[i]),m))));
function make(es){let A=new Int32Array(L);for(const [w,z,c] of es)if(w<=W&&z<=U&&w>=0&&z>=0)A[w*Z+z]=R(c);return A}
function plus(A,B,k=1){return A.map((x,i)=>R(x+k*B[i]));}
function pmul(A,B){const C=new Int32Array(L),idx=[];for(let i=0;i<L;i++)if(B[i])idx.push([Math.floor(i/Z),i%Z,B[i]]);
for(let i=0;i<L;i++)if(A[i]){
let w=Math.floor(i/Z),z=i%Z,v=A[i];
for(const [w2,z2,x] of idx){if(w+w2<=W&&z+z2<=U){let j=(w+w2)*Z+z+z2;C[j]=(C[j]+v*x)%p;}}
}return C;}
const zero=make([]),one=make([[0,0,1]]);
function Tp(A,B){return [pmul(A[0],B[0]),plus(pmul(A[0],B[1]),pmul(A[1],B[0])),plus(plus(pmul(A[0],B[2]),pmul(A[1],B[1])),pmul(A[2],B[0]))];}
function Ta(A,B,k=1){return A.map((a,i)=>plus(a,B[i],k));}
const basal=make([[0,3,-1],[2,2,-3]]), dpow=[one];
for(let j=1;j<=qa;j++)dpow.push(pmul(dpow.at(-1),basal));
const del=dpow[qa];
const triples=Array.from({length:b},()=>[]);
let jr=0;for(let i=0;i<8;i++)for(let j=0;j<(i===0?N:N-qa);j++)triples[jr++%b].push(i);
const H=triples.map(J=>{let A=[1];for(let i=0;i<8;i++)if(!J.includes(i))A=linprod(A,nodes[i]);return A;});
const quadr=[];
let whole=[1];for(let j=1;j<=t+1;j++)whole=linprod(whole,j);
for(let j=1;j<=t+1;j++){
 let over=Array(t+1).fill(0);over[t]=whole[t+1];
 for(let k=t-1;k>=0;k--)over[k]=R(whole[k+1]+j*over[k+1]);
 let den=0;for(let k=t;k>=0;k--)den=R(den*j+over[k]);
 let c=0;
 for(let h=0;h<over.length;h++)c=R(c+over[h]*fact[h]*fact[u-1]*inv(fact[h+u]));
 quadr.push(c*inv(den)%p);
}
const alpha=[];for(let i=0;i<6;i++)for(let j=i;j<6;j++)alpha.push([i,j]);
const values=Array.from({length:1+5+dirs.length},()=>Array(21).fill(0));
function extract(A,h){const m=w0+h;let a=0;for(let j=0;j<=m;j++)a=R(a+F[m-j]*A[j*Z+U]);return a;}
function wmake(A){return make(A.map((x,j)=>[j,0,x]));}
for(let A=1;A<=t+1;A++) {
 const ww=quadr[A-1];
 for(let c0=0;c0<dirs.length;c0++){
   const {g,f}=charts[c0];
   const Y=[],V=[null];
   for(let i=0;i<6;i++) {
      if(i===0){Y[0]=g[0].map((w,j)=>wmake(Array(j).fill(0).concat(w.map(x=>x*A%p))));continue;}
      V[i]=[make([[i-1,0,1],...(i===3?[[0,1,1]]:[])]),wmake(g[i][1]),wmake([0,...g[i][2]])];
      Y[i]=V[i].map(x=>pmul(x,make([[1,0,1]])));
   }
   const detTerms=[[1,1,3,5],[-1,1,4,4],[-1,2,2,5],[2,2,3,4],[-1,3,3,3]];
   let D=[zero,zero,zero];
   for(let [sg,i,j,l] of detTerms)D=Ta(D,Tp(Tp(V[i],V[j]),V[l]),sg);
   if(D[0].some((x,i)=>x!==basal[i]))throw Error('bad determinant');
   const dp=[del,pmul(dpow[qa-1],D[1]).map(x=>x*qa%p),
     plus(pmul(dpow[qa-1],D[2]).map(x=>x*qa%p),pmul(dpow[qa-2],pmul(D[1],D[1])),qa*(qa-1)/2)];
   let B=[one,zero,zero];
   for(const h of H) {
    const source=(h[0]===0?V:Y), hx=[zero,zero,zero];
    for(let i=0;i<6;i++)if(h[i])for(let q0=0;q0<=2;q0++)hx[q0]=plus(hx[q0],source[i][q0],h[i]);
    B=Tp(B,hx);
   }
   const Zs=Tp(Tp(dp,B),f.map(wmake));
   for(let l=0;l<alpha.length;l++){
    const [i,j]=alpha[l],J=Tp(Tp(Zs,Y[i]),Y[j]);
    if(c0===0) values[0][l]=R(values[0][l]+ww*extract(J[0],0));
    if(c0<5) values[1+c0][l]=R(values[1+c0][l]+ww*extract(J[1],1));
    values[6+c0][l]=R(values[6+c0][l]+ww*extract(J[2],2));
   }
 }
}
const mat = values.slice(0,11);
for(let i=5;i<dirs.length;i++){const [a,b]=dirs[i];mat.push(values[6+i].map((x,j)=>R(x-values[5+a][j]-values[5+b][j])));}
let Zm=mat.map(a=>[...a]),rank=0,det=1;
for(let j=0;j<mat.length;j++){
 let k=rank;while(k<mat.length&&Zm[k][j]===0)k++;
 if(k===mat.length)continue;
 if(k!==rank){[Zm[k],Zm[rank]]=[Zm[rank],Zm[k]];det=R(-det);}
 det=R(det*Zm[rank][j]);const v=inv(Zm[rank][j]);
 for(let i=rank+1;i<mat.length;i++){let f=R(Zm[i][j]*v);for(let l=j;l<mat.length;l++)Zm[i][l]=R(Zm[i][l]-f*Zm[rank][l]);}rank++;
}
return {k,d,t,rank,det,first:mat[0]};
}
const result=rank2(7);
console.log(result);
if (result.rank !== 21 || result.det !== 197) process.exitCode = 1;
