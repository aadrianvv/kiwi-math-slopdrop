// Exact modular replay for eight generators of degree 13 in six variables.
// Output the normalized six-by-six first-variation matrix and its determinant modulo 1009.

function test(k,p=1009, z=[0,1,2,3,4,5,6,7], alt=0){
const n=6,d=3*k+1,t=8*k+1,s=5*k,l=1,a=3,q=4,u=a*q,b=t-l-u,M=s+1-u,N=d-l-1,W=s-l,U=u,Z=U+1,L=(W+1)*Z;
const R=x=>((x%p)+p)%p;
function pow(x,e){let y=1;x=R(x);for(;e;e>>=1,x=x*x%p)if(e&1)y=y*x%p;return y;}
const inv=x=>pow(x,p-2);
let fact=[1];for(let j=1;j<=t+u+4;j++)fact.push(fact.at(-1)*j%p);
function choose(n,k){if(k<0||k>n)return 0;let r=1;for(let i=1;i<=k;i++)r=r*(n-i+1)%p*inv(i)%p;return r;}
function linprod(A,r){let o=Array(A.length+1).fill(0);for(let i=0;i<A.length;i++){o[i]=R(o[i]-A[i]*r);o[i+1]=R(o[i+1]+A[i])}return o;}
function pmul1(A,B,D=W){const C=Array(Math.min(D+1,A.length+B.length-1)).fill(0);for(let i=0;i<A.length;i++)for(let j=0;j<B.length&&i+j<C.length;j++)C[i+j]=R(C[i+j]+A[i]*B[j]);return C;}
const lag=Array.from({length:6},(_,j)=>{
let A=[1], den=1;for(let i=0;i<6;i++)if(i!=j){A=linprod(A,z[i+1]);den=R(den*(z[j+1]-z[i+1]));}
return {A:A.map(x=>R(x*inv(den))), den};
});
const gs=[], fs=[];
for(let h=1;h<=5;h++){
 const zp=Array(8).fill(0),f=Array(W+1).fill(0);
 for(let j=1;j<=6;j++){
const C=lag[j-1].A,B=lag[0].A;
zp[j]=R(-z[j]*(z[7]-z[j])*inv(z[7])*(C[h]*inv(C[0])-B[h]*inv(B[0])));
}
 for(let m=1;m<=W;m++)for(let j=1;j<=7;j++)f[m]=R(f[m]-(s+1)*zp[j]*pow(inv(z[j]),m+1));
 fs.push(f);
 const g=Array.from({length:6},()=>Array(6).fill(0));
 for(let j=1;j<=6;j++){
  const C=lag[j-1].A, E=Array(6).fill(0);
  for(let i=1;i<=6;i++)if(i!==j&&zp[i]!==0){
    let A=[1];for(let m=1;m<=6;m++)if(m!==i&&m!==j)A=linprod(A,z[m]);
    for(let k=0;k<6;k++)E[k]=R(E[k]+zp[i]*(inv(z[7]-z[i])*C[k]-(A[k]??0)*inv(lag[j-1].den)));
  }
  for(let i=0;i<6;i++)for(let k=0;k<6;k++)g[i][k]=R(g[i][k]+pow(z[j],i)*E[k]);
 }
 const g00=g[0][0];for(let i=0;i<6;i++)g[i][i]=R(g[i][i]-g00);
 gs.push(g);
}
let F=[1];for(let i=1;i<=7;i++){const f=Array(W+1).fill(0).map((_,m)=>R(choose(s+m,m)*pow(inv(z[i]),m)));F=pmul1(F,f);}
function make(entries){const A=new Int32Array(L);for(const [w,z,c] of entries)if(w<=W&&z<=U)A[w*Z+z]=R(c);return A}
function plus(A,B,k=1){return A.map((x,i)=>R(x+k*B[i]));}
function pmul(A,B){const C=new Int32Array(L),idx=[];for(let i=0;i<L;i++)if(B[i])idx.push([Math.floor(i/Z),i%Z,B[i]]);
for(let i=0;i<L;i++)if(A[i]){
let w=Math.floor(i/Z),z=i%Z,v=A[i];
for(const [w2,z2,x] of idx){if(w+w2<=W&&z+z2<=U){let j=(w+w2)*Z+z+z2;C[j]=(C[j]+v*x)%p;}}
}return C;}
function pw(A,n){let Z=one;for(let j=0;j<n;j++)Z=pmul(Z,A);return Z;}
const one=make([[0,0,1]]);
const del=make([[0,3,-1],[3,2,-3]]),de4=pw(del,q),de3=pw(del,q-1);
const basis=[null,...Array.from({length:5},(_,i)=>make([[i+1,0,1],...(i+1===a?[[0,1,1]]:[])]))];
const Y=basis;
const partial=[null,
plus(pmul(Y[3],Y[5]),pw(Y[4],2),-1),
plus(pmul(Y[3],Y[4]).map(x=>2*x%p),pmul(Y[2],Y[5]).map(x=>2*x%p),-1),
plus(plus(pmul(Y[1],Y[5]),pmul(Y[2],Y[4]).map(x=>2*x%p)),pw(Y[3],2).map(x=>3*x%p),-1),
plus(pmul(Y[2],Y[3]).map(x=>2*x%p),pmul(Y[1],Y[4]).map(x=>2*x%p),-1),
plus(pmul(Y[1],Y[3]),pw(Y[2],2),-1)];
const ddel=gs.map(g=>{
let w=make([]);for(let j=1;j<=5;j++) w=plus(w,pmul(partial[j],make(g[j].map((x,i)=>[i,0,x]))));return pmul(de3,w).map(x=>q*x%p);
});
const omission=Array.from({length:b},()=>[]);
let j=0,labels=Array.from({length:8},(_,i)=>(i+alt)%8);
for(let i of labels)for(let h=0;h<(i==0?N:N-q);h++) omission[j++%b].push(i);
const H=omission.map(J=>{let A=[1];for(let i=0;i<8;i++)if(!J.includes(i))A=linprod(A,z[i]);return A;});
const quadr=[];
let whole=[1];for(let j=0;j<=t;j++)whole=linprod(whole,j);
for(let j=0;j<=t;j++){
 let over=Array(t+1).fill(0);over[t]=whole[t+1];
 for(let k=t-1;k>=0;k--)over[k]=R(whole[k+1]+j*over[k+1]);
 let den=0;for(let k=t;k>=0;k--)den=R(den*j+over[k]);
 let c=0;
 for(let h=0;h<over.length;h++)c=R(c+over[h]*fact[h]*fact[u-1]*inv(fact[h+u]));
 quadr.push(c*inv(den)%p);
}
const mat=Array.from({length:6},()=>Array(6).fill(0));
function extract(A){let o=0;for(let j=0;j<=W;j++)o=R(o+F[W-j]*A[j*Z+U]);return o;}
const extra=gs.map((g,i)=>make(fs[i].map((x,j)=>[j,0,x+(g[0][j]??0)*u])));
for(let A=0;A<=t;A++){
 let B=one,DB=Array.from({length:5},()=>make([]));
 for(const h of H) {
  const B0= B, hx=make(h.map((v,j)=>[j,0,j===0?A*v:v]).concat([[0,1,h[a]]]));
  B=pmul(B,hx);
  for(let i=0;i<5;i++){
    const gx=Array(6).fill(0);
    for(let j=0;j<6;j++)for(let w=0;w<6;w++)gx[w]=R(gx[w]+(j===0?A:1)*h[j]*gs[i][j][w]);
    DB[i]=plus(pmul(DB[i],hx),pmul(B0,make(gx.map((x,i)=>[i,0,x]))));
  }
 }
 const base=pmul(de4,B);
 const Dbase=DB.map((v,i)=>plus(plus(pmul(de4,v),pmul(ddel[i],B)),pmul(base,extra[i])));
 const Ys=Y.slice();Ys[0]=make([[0,0,A]]);
 for(let j=0;j<6;j++) {
   mat[0][j]=R(mat[0][j]+quadr[A]*extract(pmul(base,Ys[j])));
   for(let h=0;h<5;h++){
     const Gy=make(gs[h][j].map((x,i)=>[i,0,j===0?A*x:x]));
     mat[h+1][j]=R(mat[h+1][j]+quadr[A]*extract(plus(pmul(base,Gy),pmul(Dbase[h],Ys[j]))));
   }
 }
}
let Zm=mat.map(a=>[...a]),rank=0,det=1;
for(let j=0;j<6;j++){
 let k=rank;while(k<6&&Zm[k][j]===0)k++;
 if(k===6)continue;
 if(k!==rank){[Zm[k],Zm[rank]]=[Zm[rank],Zm[k]];det=R(-det);}
 det=R(det*Zm[rank][j]);const v=inv(Zm[rank][j]);
 for(let i=rank+1;i<6;i++){let f=R(Zm[i][j]*v);for(let l=j;l<6;l++)Zm[i][l]=R(Zm[i][l]-f*Zm[rank][l]);}rank++;
}
return {k,d,t,rank,det:rank===6?det:0,mat};
}
const result=test(4); console.log(JSON.stringify(result)); if(result.det!==191) throw Error('Unexpected determinant');
