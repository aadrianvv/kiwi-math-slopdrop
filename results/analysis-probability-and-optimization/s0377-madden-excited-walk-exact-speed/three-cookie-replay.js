
let gcd=(a,b)=>{if(a<0n)a=-a;while(b){[a,b]=[b,a%b]}return a||1n};
function R(a,b=1n){a=BigInt(a);b=BigInt(b);if(b<0n){a=-a;b=-b}let g=gcd(a,b);return [a/g,b/g]}
let add=(x,y)=>R(x[0]*y[1]+y[0]*x[1],x[1]*y[1]),neg=x=>R(-x[0],x[1]),mul=(x,y)=>R(x[0]*y[0],x[1]*y[1]),div=(x,y)=>R(x[0]*y[1],x[1]*y[0]),flt=x=>Number(x[0])/Number(x[1]);
const Z=R(0),C=(x)=>[x],shift=(a,k)=>[...Array(k).fill(Z),...a],plus=(a,b)=>Array.from({length:Math.max(a.length,b.length)},(_,i)=>add(a[i]||Z,b[i]||Z)),times=(a,b)=>{let r=Array(a.length+b.length-1).fill(Z);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)r[i+j]=add(r[i+j],mul(a[i],b[j]));return r};
let scale=(a,x)=>a.map(y=>mul(x,y)),minus=(a,b)=>plus(a,scale(b,R(-1))),pow=(a,n)=>Array.from({length:n}).reduce(r=>times(r,a),[R(1)]);
const ap=[R(1),R(1)],am=[R(1),R(-1)],an=pow([R(1),R(4,5)],3),p=R(9,10),q=R(1,10);
const p2=mul(p,p),q2=mul(q,q),q3=mul(q,q2);
let g0=[scale(pow(ap,2),p),scale(times(am,pow(ap,2)),mul(p,q)),scale(times(pow(am,2),pow(ap,2)),mul(p,q2)),scale(times(pow(am,3),ap),q3)].reduce(plus,[Z]);
let g1=[scale(pow(ap,2),p2),scale(times(am,pow(ap,2)),mul(R(2),mul(p2,q))),scale(times(pow(am,2),ap),mul(R(3),mul(p,q2))),scale(pow(am,3),q3)].reduce(plus,[Z]);
let rns=[minus(g0,times(an,ap)),minus(g1,an)];
function build(L,rn){
 let b=times(rn,pow(ap,L-1)),u=[],D=pow(ap,L+1);
 for(let k=0;k<=L;k++){let a=div(b[k+1]||Z,R(5*(k+1)-12,5));u.push(a);b=minus(b,scale(shift(minus(D,times(an,pow(ap,L-k))),k),a));}
 if(b.slice(0,L+2).some(x=>x[0]!==0n))throw Error("residual zero jet failed");
 return {U:u,B:b,D:L+1};
}

let rrpow=(x,k)=>R(x[0]**BigInt(k),x[1]**BigInt(k));
function rex(a,z){let y=Z,d=Z;for(let i=a.length-1;i>=0;i--){d=add(mul(d,z),y);y=add(mul(y,z),a[i])}return [y,d]}
function logdR(t){
 const main=R(t),a=R(4,5),x=R(Math.max(24,t)),y=add(x,a), invx=div(R(1),x),invy=div(R(1),y);
 const z=div(a,add(mul(R(2),x),a)); let diff=Z;
 for(let j=0;j<7;j++)diff=add(diff,mul(R(-2,2*j+1),rrpow(z,2*j+1)));
 diff=add(diff,mul(R(-1,2),add(invx,neg(invy))));
 let cs=[R(-1,12),R(1,120),R(-1,252),R(1,240),R(-1,132),R(691,32760),R(-1,12)];
 for(let j=0;j<cs.length;j++){let k=2*j+2;diff=add(diff,mul(cs[j],add(rrpow(invx,k),neg(rrpow(invy,k)))))}
 for(let j=t;j<Math.max(24,t);j++)diff=add(diff,neg(div(a,mul(R(j),add(R(j),a)))));
 return add(div(R(1),main),mul(R(3),diff));
}
const S=10n**40n;
const fix=x=>x[0]*S/x[1],sfix=x=>R(x,S);
function hdR({U,B,D},max) {
 let prod=R(1);
 const [p,dp]=rex(U,R(1));
 let h=fix(add(neg(dp),neg(mul(logdR(1),p))));
 for(let t=1;t<=max;t++){
  const z=R(1,t),zp=add(R(1),z),[b,db]=rex(B,z),den=rrpow(zp,D);
  const c=div(b,den);
  const dc=div(mul(neg(rrpow(z,2)),add(db,neg(div(mul(b,R(D)),zp)))),den);
  h+=fix(mul(prod,add(dc,neg(mul(logdR(t),c)))));
  prod=mul(prod,div(rrpow(add(R(1),mul(R(4,5),z)),3),zp));
 }
 return h;
}
function approx(){
 let j=rns.map(rn=>build(6,rn)),h=j.map(x=>hdR(x,512)),ld=logdR(1), cc=div(add(ld,sfix(h[0])),add(R(1),neg(sfix(h[1]))));
 let pi0=div(R(1),add(j[0].U[0],mul(cc,j[1].U[0]))),pi1=mul(pi0,cc);
 let speed=div(R(1),add(R(1),mul(R(-2),add(mul(pi0,j[0].U[1]),mul(pi1,j[1].U[1])))));
 return {logQ:String(fix(ld)),h:h.map(String),propFixed:[pi0,pi1,speed].map(x=>String(fix(x)))};
}

console.log(approx());
