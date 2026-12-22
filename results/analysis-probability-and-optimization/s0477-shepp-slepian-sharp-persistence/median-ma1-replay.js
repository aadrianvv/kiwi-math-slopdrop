const raw = [
 [99518721999702,37023689400],[97472855597131,85594165887],
 [93827455200273,132832316452],[88641552700440,177895754746],
 [82000198597390,220039444233],[74012419157855,258570484596],
 [64809365193698,292855956312],[54542147138884,322332810348],
 [43379350762605,346517004161],[31504267969616,365011418783],
 [19111886747362,377512369040],[6405689286261,383814586040]
];
const Q=10n**14n, W=10n**12n, P=10n**16n, N=24n;
const rat=(a,b=1n)=>b>0n?[a,b]:[-a,-b];
const add=(a,b)=>rat(a[0]*b[1]+b[0]*a[1],a[1]*b[1]);
const sub=(a,b)=>add(a,[-b[0],b[1]]);
const mul=(a,b)=>rat(a[0]*b[0],a[1]*b[1]);
const div=(a,b)=>rat(a[0]*b[1],a[1]*b[0]);
const sq=a=>mul(a,a);
const lt=(a,b)=>a[0]*b[1]<b[0]*a[1];
const abs=x=>x<0n?-x:x;
const must=(test,msg)=>{if(!test)throw Error(msg);};
const fac=[1n];
for(let i=1n;i<=60n;i++)fac.push(fac.at(-1)*i);
const bin=(a,b)=>fac[Number(a)]/(fac[Number(b)]*fac[Number(a-b)]);
function pval(x,der) {
  let v=0n;
  for(let i=0n;i<=N/2n;i++){
    const m=N-2n*i;
    if(m<der)continue;
    v+=(i%2n?-1n:1n)*bin(N,i)*bin(2n*N-2n*i,N)*
       (der?m:1n)*x**(m-der)*Q**(N-m+der);
  }
  return rat(v,2n**N*Q**N);
}
const nodes=[];
for(const [xr,wr] of raw){
  const a=BigInt(xr),w=BigInt(wr),l=a-2n,u=a+2n;
  must(pval(l,0n)[0]*pval(u,0n)[0]<0n,"node");
  const p=pval(a,1n),dd=rat(abs(p[0]),p[1]),e=rat(2n*N**4n,Q);
  const d0=sub(dd,e),d1=add(dd,e);
  must(lt(rat(0n),d0),"derivative");
  const hi=div(rat(6n),mul(sub(rat(1n),sq(rat(u,Q))),sq(d0)));
  const lo=div(rat(6n),mul(sub(rat(1n),sq(rat(l,Q))),sq(d1)));
  must(lt(sub(rat(w,W),rat(1n,10n**8n)),lo) &&
       lt(hi,add(rat(w,W),rat(1n,10n**8n))),"weight");
  nodes.push([3n*(Q+a),w],[3n*(Q-a),w]);
}
const E=new Map();
function eg(x) {
  x=abs(x);
  if(x>=10n*Q)return 0n;
  if(E.has(x))return E.get(x);
  let y=x*x*P/(128n*Q*Q),t=P,s=P;
  for(let k=1n;k<=18n;k++){t=t*y/(k*P);s+=(k%2n?-1n:1n)*t;}
  if(s>P)s=P;
  if(s<0n)s=0n;
  for(let k=0;k<6;k++)s=s*s/P;
  E.set(x,s);
  return s;
}
const h0=11160448n*(Q/10000000n);
const hm=11160n*(Q/10000n), hp=11161n*(Q/10000n);
const gamma=rat(3989422804014327n,P);
const gl=rat(39894228040143n,10n**14n),gh=rat(39894228040144n,10n**14n);
const pil=rat(314159265358979n,10n**14n),pih=rat(314159265358980n,10n**14n);
must(lt(mul(mul(rat(2n),pih),sq(gl)),rat(1n)) &&
     lt(rat(1n),mul(mul(rat(2n),pil),sq(gh))),"Gaussian factor");
function f1(x){
  let a=0n;
  for(let k=0n;k<=20n;k++){
    let j=2n*k+1n;
    a+=(k%2n?-1n:1n)*((P*x**j)/(Q**j*(2n**k)*fac[Number(k)]*j));
  }
  const c=add(rat(1n,2n),mul(gamma,rat(a,P))),p=mul(gamma,rat(eg(x),P));
  return sub(sq(c),mul(p,add(mul(rat(x,Q),c),p)));
}
must(lt(f1(hm),sub(rat(1n,2n),rat(1n,10n**10n))) &&
     lt(add(rat(1n,2n),rat(1n,10n**10n)),f1(hp)),"median");
function perms(d){
  let out=[];
  function go(a,used,sg){
    if(a.length===d){out.push([a,BigInt(sg)]);return;}
    for(let i=0;i<d;i++) if(!(used>>i&1)){
      let p=sg;
      for(const v of a)if(v>i)p=-p;
      go([...a,i],used|1<<i,p);
    }
  }
  go([],0,1);
  return out;
}
function sumdet(d){
  let cum=[0n],tot=0n,ps=perms(d),mat=Array(d*d);
  function go(j,w){
    if(j<d){
      for(const [x,k] of nodes){cum[j+1]=cum[j]+x;go(j+1,w*k);}
      return;
    }
    for(let i=0;i<d;i++)for(let k=0;k<d;k++)mat[d*i+k]=eg(h0+cum[i]-cum[k+1]);
    let z=0n;
    for(const [a,sc] of ps){
      let y=sc;for(let i=0;i<d;i++)y*=mat[d*i+a[i]];z+=y;
    }
    tot+=w*z;
  }
  go(0,1n);
  return rat(tot,(P*W)**BigInt(d));
}
for(const d of [3,4]){
  const val=mul(sumdet(d),rat(gamma[0]**BigInt(d),gamma[1]**BigInt(d)));
  const [l,u]=d===3?[30420n,30423n]:[18544n,18547n];
  must(lt(rat(l,100000n),val)&&lt(val,rat(u,100000n)),"quadrature");
}
console.log("Median bracket and both integer quadratures verified");
