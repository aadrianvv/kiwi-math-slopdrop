#!/usr/bin/env node
// Direct finite BigInt diagnostics for sections 5–6; not used in the proof.
const rawLog = console.log;
let diagnostics = 0;
console.log = result => { rawLog(result); diagnostics++; if (result[0] !== "PASS") process.exitCode = 1; };

console.log((function(){let fac=[1n];for(let i=1;i<200;i++)fac.push(fac.at(-1)*BigInt(i));let fall=(a,b)=>{let r=1n;for(let i=0;i<b;i++)r*=BigInt(a-i);return r},choose=(a,b)=>fall(a,b)/fac[b];let num=0;
for(let g=0;g<=10;g++)for(let v=0;v<=g;v++)for(let sig=2*v;sig<=g+v;sig++)for(let U=-3;U<=4;U++)for(let V=-3;V<=4;V++){let n=g+v,F=[],mult=1n,leading=1n;for(let D=0;D<=sig/2;D++){let a=n-sig+D,b=sig-2*D,r=0n;for(let q=0;q<=g;q++)r+=(-1n)**BigInt(g-q)*choose(g,q)*choose(U+q,a)*choose(V+2*(g-q),b)*choose(q,D);F.push(r*fac[a]*fac[b]*fac[D]*(-2n)**BigInt(2*D));}for(let j=0;j<v;j++){F=F.slice(1).map((w,i)=>w-F[i]);leading*=BigInt(2*(U+V+g-j)+1)}if(!F.every(w=>w===F[0])||F[0]*2n**BigInt(v)!=(-2n)**BigInt(sig)*fac[g]*leading)return ['FAIL',g,v,sig,U,V,String(leading),String(F[0])];num++}return ['PASS',num]})());
console.log((function(){let fac=[1n];for(let i=1;i<2000;i++)fac.push(fac.at(-1)*BigInt(i));let fall=(a,b)=>{let r=1n;for(let i=0;i<b;i++)r*=BigInt(a-i);return r},choose=(a,b)=>fall(a,b)/fac[b];let num=0;
for(let [d,a,R,alpha,cjets] of [
[100,1,2,0,[[1,0,1],[0,0,99]]],
[152,2,3,1,[[1,0,1],[0,0,150]]],
[152,2,4,0,[[2,0,1],[0,1,-2],[1,0,2],[0,0,-1]]],
[152,2,6,0,[[0,2,1],[0,1,3],[0,0,-3]]],
[219,3,8,0,[[1,2,1],[2,1,1],[3,0,-3]]]
]){let t=(8*d-6+a)/3,e=33*a+1,ell=10*a,s=t-d,M=s+1-3*e,D0=d+2*e-alpha-1-ell;
let H=(Z,S)=>{let val=0n;for(let [i,j,c]of cjets)for(let l=0;l<=i;l++)val+=BigInt(c)*choose(i,l)*2n**BigInt(l)*fall(Z-2*S,i-l)*fall(S,j+l);return val};
let zs=-d-a+alpha+R,k=0;while(Array.from({length:a+1},(_,w)=>H(zs+k,w)).every(x=>x==0n))k++;let V=Array.from({length:a+1},(_,w)=>H(zs+k,w)),hc=[];for(let i=0;i<=a;i++){hc.push(V[0]/fac[i]);V=V.slice(1).map((w,j)=>w-V[j]);}while(!hc.at(-1))hc.pop();let p=hc.length-1;
for(let r=0;r<=a;r++)for(let h=a;h<=2*a;h++){let u=e+r,star=k-D0-h;for(let hp=r-a;hp<=h;hp++){let n=e+hp,sig=a+1+ell-R-hp,P=[];for(let D=0;D<=sig/2;D++){let zpow=sig-2*D,xpow=n-sig+D;let get=(rho)=>{let A=M+ell-2*rho,B=rho-2*r;let v=0n;for(let q=0;q<=u;q++){let ip=choose(u,q)*choose(A+q,xpow)*(-1n)**BigInt(u-q);if(!ip)continue;let wsum=0n;for(let [i,j,c]of cjets)for(let l=0;l<=i;l++)wsum+=BigInt(c)*choose(i,l)*2n**BigInt(l)*fall(B+2*(u-q),i-l)*choose(B+2*(u-q)-i+l,zpow)*fall(q,j+l)*choose(q-j-l,D);v+=ip*wsum}return v*fall(D0+rho+h,h-hp)};
let vals=Array.from({length:3*a+1},(_,j)=>get(2*a+j)),tot=0n;for(let j=0;j<=3*a;j++){tot+=vals[0]*choose(star-2*a,j);vals=vals.slice(1).map((w,i)=>w-vals[i])}if(tot!=get(star))return ['interp',d,a,r,h,hp,D];if(hp<h&&tot)return ['nonzero',d,a,r,h,hp,D];P.push(tot*fac[D]*fac[zpow]*fac[xpow]*(-2n)**BigInt(2*D));num++}
if(hp===h){let v=h-r+p;for(let i=0;i<v;i++)P=P.slice(1).map((w,j)=>w-P[j]);if(!P[0]||!P.every(x=>x===P[0]))return ['degree',d,a,r,h,hp,p,P.length,String(P[0])];}}}}
return ['PASS',num]})());

if (diagnostics !== 2) throw Error("missing diagnostic");
