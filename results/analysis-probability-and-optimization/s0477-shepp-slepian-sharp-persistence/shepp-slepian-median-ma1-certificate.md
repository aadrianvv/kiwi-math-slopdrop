# The proposed Gaussian MA(1) reduction fails even at the Slepian calibration median

Same-package companion to the sharp Brownian-window persistence theorem. For \(S_t=B_{t+1}-B_t\), let \(F_n(h)=\Pr(\max_{0\le t\le n}S_t\le h)\), and let \(\widehat h\) satisfy \(F_1(\widehat h)=1/2\). Then
\[
 F_3(\widehat h)-F_2(\widehat h)+\tfrac18>0.005.
\tag{1}
\]
In [Aurzada–Bothe–Druet–Kettner–Profeta, Studia Math. 283 (2025), Proposition 3.1, p. 263](https://www.impan.pl/shop/en/publication/transaction/download/product/115926#page=7), this is the particular barrier used to calibrate their scalar Gaussian MA(1) identification. At that barrier its scalar cutoff is zero. For any centered stationary Gaussian MA(1) sequence \(G_i\), set \(I_i=1_{\{G_i\le0\}}\). The expected product of the three centered indicators is zero by sign-complement symmetry, and \(I_0,I_2\) are independent. Expanding gives
\[
 \mathbb E[I_0I_1I_2]=\mathbb E[I_0I_1]-\tfrac18.
\]
Thus (1) disproves the claimed finite-window representation even at its own calibration barrier. This does not assert a numerical inequality between limiting exponents.

## 1. Exact integrals and controlled errors

Write \(\gamma=(2\pi)^{-1/2}\), \(\phi(x)=\gamma e^{-x^2/2}\), and let \(\Phi\) be its cdf. The [one-block formula, Noonan–Zhigljavsky (2019), (2.7)](https://arxiv.org/pdf/1812.11101#page=3) is
\(F_1(h)=\Phi(h)^2-\phi(h)(h\Phi(h)+\phi(h))\).
The certificate below brackets \(\widehat h\) between \(1.1160\) and \(1.1161\). The cdf is continuous, and strictly increasing here (indeed everywhere, by the positive Gaussian probability of a uniform neighborhood of a linear Brownian drift with maximum strictly between any two specified thresholds). Use \(h_0=1.1160448\).

For \(d=n+1\), use the [exact Shepp determinant in the integer-window representation, (2.9)–(2.10)](https://arxiv.org/pdf/1812.11101#page=4), with deficits \(x_i=h-s_i\), \(i=0,\ldots,d-1\), and \(a_j=\sum_{i<j}x_i\):
\[
 F_{d-1}(h)=\int_{[0,\infty)^d}\det[\phi(h+a_i-a_{j+1})]_{i,j=0}^{d-1}\,dx.
\tag{2}
\]
The integrand is the density of the independent integer increments \(S_0,\ldots,S_{d-1}\) times the conditional survival probability, as follows from the noncrossing-bridge formula, so is nonnegative and bounded by \(\prod_i\phi(h-x_i)\). Removing the complement of the cube \([0,6]^d\) costs at most \(d\Phi(h_0-6)<3\cdot10^{-6}\) by Mills' inequality, for \(d=3,4\).

Use the tensor 24-node Gauss–Legendre rule on \([0,6]^d\). In any one variable a determinant term is a product of \(d\) Gaussian densities, hence a constant of magnitude at most \(\gamma^d\) times a translate of \(e^{-a x^2/2}\), with \(0\le a\le d\). Its 48th derivative is bounded by \(\gamma^d d^{24}47!!\), by the 48th moment of the normal law of variance \(a\) in the Fourier formula. Multiply by \(d!\) for the determinant. The one-variable Gauss bound is the derivative bound times
\(6^{49}(24!)^4/[49(48!)^3]\); this follows by 48th-order Hermite interpolation at the nodes and the squared norm of the monic Legendre polynomial. Telescoping the tensor rule multiplies by at most \(d6^{d-1}\), since every coordinate rule has positive weights of mass 6. With \(\gamma<2/5\), this is \(<4\cdot10^{-5}\) for both dimensions.

The exact-integer code below checks each positive node on \([-1,1]\) within \(2\cdot10^{-14}\) of the supplied center and its weight on \([0,6]\) within \(10^{-8}\) of the supplied center. For weights use \(6/[(1-r^2)P'_{24}(r)^2]\), and \(\|P''_{24}\|_\infty\le24^4\) by twice applying Markov's inequality to \(\|P_{24}\|_\infty=1\). Distinct brackets and symmetry certify all nodes. On the cube the node error in each coordinate is at most \(6\cdot10^{-14}\); the single-coordinate first derivative is at most \(d!\gamma^d\sqrt d\le48\). The weight error in the tensor sum is at most \(d7^{d-1}(24\cdot10^{-8})d!(2/5)^d<2.1\cdot10^{-4}\), since both weight masses are \(<7\) and the kernel's supremum is at most \(d!\gamma^d\).

The code evaluates \(e^{-x^2/2}\) at its rational grids by scaling the exponent by \(1/64\), using its 18-term alternating Taylor polynomial after the constant, and squaring six times. For \(|x|\ge10\) its zero replacement has error \(<e^{-50}\); otherwise the scaled exponent is in \([0,25/32]\). The Taylor remainder is at most \((25/32)^{19}/19!\). The fixed-point truncation error of each term is at most \(5\cdot10^{-16}\) by geometric propagation, the sum error before squaring is \(<10^{-14}\), and six squares on \([0,1]\) amplify that by at most 64 plus \(63\cdot10^{-16}\) rounding. Thus the exponential uniform error is \(<10^{-12}\). The supplied \(\gamma\) has error \(<10^{-14}\), as checked by rational squaring against \(3.14159265358979<\pi<3.14159265358980\). The combined node and Gaussian integrand-evaluation error after adding all tensor weights is \(<10^{-6}\); for the Gaussian inputs use the determinant expansion and a telescoping product bound \(d!d\,10^{-12}\). All determinant sums themselves are exact integers at their specified scaling.

For the median bracketing use \(\Phi(x)=1/2+\gamma\sum_{r\ge0}(-1)^r x^{2r+1}/[2^r r!(2r+1)]\) to degree 41; the alternating remainder at these \(x<1.2\), plus fixed-point truncation and \(\gamma\) error, is \(<2\cdot10^{-14}\). Including the exponential bound, the resulting error in \(F_1\) is \(<10^{-10}\). Finally \(|h_0-\widehat h|<5.6\cdot10^{-5}\). Constant drift on the Brownian path up to \(T+1\) changes the barrier by that amount; by the Cameron–Martin density (depending only on the endpoint), the variation between \(F_T\) at the two thresholds is at most \(\sqrt{T+1}|h_0-\widehat h|\), less than \(1.12\cdot10^{-4}\). All errors combined are \(<0.0004\) for each of \(F_2,F_3\) at the median. The rational quadrature values are in \((.30420,.30423)\) and \((.18544,.18547)\), respectively, yielding (1).

## 2. Reproducible integer check (JavaScript, no libraries)

~~~js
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
~~~