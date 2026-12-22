const Q=1000000000000n, ONE=[Q,Q];
function ceil(x,y) {return (x+y-1n)/y}
function R(p,q=1){p=BigInt(p)*Q;q=BigInt(q);return [p/q,ceil(p,q)]}
function A(x,y){return [x[0]+y[0],x[1]+y[1]]}
function S(x,y){return [x[0]-y[1],x[1]-y[0]]}
function M(x,y){if(x[0]<0n||y[0]<0n)throw Error('negative product');return [x[0]*y[0]/Q,ceil(x[1]*y[1],Q)]}
function D(x,y){if(x[0]<0n||y[0]<=0n)throw Error('invalid quotient');return [x[0]*Q/y[1],ceil(x[1]*Q,y[0])]}
const qp=Array.from({length:32},(_,i)=>Q**BigInt(i));
function floorroot(x,p,q) {
  if(x===0n)return 0n;
  const n=BigInt(q), xp=x**BigInt(p);
  const target=p<=q ? xp*qp[q-p] : xp/qp[p-q];
  // The tentative root is only a speed hint; the two exact inequalities certify it.
  let z=BigInt(Math.floor(Number(Q)*(Number(x)/Number(Q))**(p/q)));
  while(z**n>target) --z;
  while((z+1n)**n<=target) ++z;
  return z;
}
function P(x,p,q){if(x[0]<0n)throw Error('negative power');return [floorroot(x[0],p,q),floorroot(x[1],p,q)+1n]}
function SQ(x){return M(x,x)}
function OUT(f,x,sign=1) {
  if(sign===1)return [f([x[0],x[0]])[0],f([x[1],x[1]])[1]];
  return [f([x[1],x[1]])[0],f([x[0],x[0]])[1]];
}
const pi=[3141592653589n,3141592653590n], a=R(3,20), b=R(17,20), w=R(7,10), half=R(1,2), bh=R(17,40), v=R(7,20), two=R(2);
function integral(f,l=R(0),r=R(1),N=65536) {
  const d=r[0]-l[0], n=BigInt(N);let lo=0n,hi=0n;
  if(l[0]!==l[1]||r[0]!==r[1])throw Error('inexact limits');
  for(let i=0n;i<n;i++){const f_i=f([l[0]+d*i/n,l[0]+ceil(d*(i+1n),n)]);lo+=f_i[0];hi+=f_i[1];}
  return [lo*d/(Q*n),ceil(hi*d,Q*n)];
}
function all(N) {
 const base=t=>D(M(R(4),SQ(t)),SQ(A(ONE,SQ(t))));
 const iX=integral(t=>{
   const x=M(a,OUT(base,t));
   return D(M(P(x,9,20),A(w,x)),M(SQ(S(ONE,x)),A(ONE,SQ(t))));
 },R(0),ONE,N);
 const X=M(D(R(4),M(pi,P(b,1,2))),iX);
 const iI=integral(t=>{
   const y=M(a,SQ(t));
   const by=S(b,y),ay=S(a,y);
   return D(P(t,9,10),A(M(b,P(M(a,by),1,2)),M(by,P(M(b,ay),1,2))));
 },R(0),ONE,N);
 const I=M(D(M(two,P(a,19,20)),pi),iI);
 const Af=y=>D(P(D(a,S(b,y)),1,2),M(P(y,21,20),S(ONE,y)));
 const Bf=y=>D(P(S(ONE,M(two,y)),1,2),M(P(y,31,20),S(ONE,y)));
 const J=D(integral(Af,a,bh,N),pi), K=D(integral(Bf,bh,half,N),pi), L=D(integral(Af,bh,half,N),pi);
 const iQ=integral(t=>{const z=S(b,M(v,SQ(t)));return D(ONE,M(P(z,21,20),S(ONE,z)));},R(0),ONE,N);
 const B=M(D(M(two,P(M(a,v),1,2)),pi),iQ);
 const Uminus=A(A(I,J),K), Uplus=A(S(L,K),B);
 const iH=integral(t=>{
   const x=M(half,OUT(base,t));
   return D(P(x,9,20),M(S(ONE,x),A(ONE,SQ(t))));
 },R(0),ONE,N);
 const H=M(D(M(two,P(two,1,2)),pi),iH);
 const iV=integral(t=>{
   const t2=SQ(t);
   return D(M(P(A(ONE,t2),1,10),P(t,9,10)),A(ONE,SQ(t2)));
 },R(0),ONE,N);
 const V=S(M(D(R(80),M(pi,P(two,1,20))),iV),R(10));
 const e=A(SQ(Uminus),SQ(Uplus)), f=SQ(X),g=SQ(V),h=M(two,SQ(H));
 const det=S(M(S(ONE,e),S(ONE,h)),M(f,g));
 const dx=S(A(e,M(f,R(843,1000))),ONE),dy=S(A(g,M(h,R(843,1000))),R(843,1000));
 return {X,Uminus,Uplus,H,V,I,J,K,L,B,e,f,g,h,det,dx,dy};
}
const m=all(65536);
for (const k of ["X","Uminus","Uplus","H","V","dx","dy"])
  console.log(k,m[k].map(x=>x.toString())); // numerators with denominator 10^12
if (m.dx[0]<528296854n || m.dy[0]<315035624n) throw Error("not certified");
