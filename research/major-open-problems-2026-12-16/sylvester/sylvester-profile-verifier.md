# Deterministic certificate for the radial simplex tangent

Companion to [sylvester-profile-comparator.md](sylvester-profile-comparator.md). This derives the three numerical inputs of its §2 and the finite inequality in §4.4. The integration over the original random sample is replaced by three sorted cofactor coordinates. The upper and lower bounds do **not** rely on stochastic error estimates.

## 1. Cofactor measure

Let $Z$ be a $3\times4$ array of iid rate-one exponential entries. Row totals are independent of their simplex proportions and have mean four. Hence, for a four-vector $\lambda$,
\[
             \psi(\lambda)=\frac{E|\det(\lambda;Z)|}{64m_*}.
\]
Almost surely each cofactor of Z is nonzero and their absolute values are distinct (nonzero polynomial exceptions). Let k be the index of the largest absolute cofactor. Normalize the null vector a of Z by $a_k=1$. Fix k and the other three coordinates $\theta$ of a as integration parameters. If U is the matrix of the three remaining columns, the omitted column is $-U\theta$. The conditional change of variables from that column to $\theta$ has Jacobian $|\det U|$ and the determinant in the integrand is $|\det U||a\cdot\lambda|$ in absolute value. Integrating out U gives the density
\[
  \frac{6}{64m_*}\det M\,|a\cdot\lambda|\,d\theta,\qquad
  M=\int_{\substack{u\ge0\\ -u\cdot\theta\ge0}}
         uu^{\mathsf T}\exp\left(-\sum_j u_j+u\cdot\theta\right)du .
\]
Indeed expanding the two determinants and integrating their three independent rows gives $3!\det M$. Include all choices of k; the chart restriction is $|\theta_i|\le1$. All signs cannot be equal. Reversing all signs of a has no effect on the absolute evaluation.

Write $l_i=|a_i|$. The following rational formulas are stated for $l_k=1$. The right sides extend homogeneously with degree $-5$: when changing to a different unit coefficient j, the linear row-coordinate change has determinant magnitude $l_j$, so the new moment matrix is $l_j$ times a congruence with this linear map, and its determinant is multiplied by $l_j^5$.
* If i is the sole member of one sign, then
\[
                     \det M=4\,l_i^{10}/\prod_{j\ne i}(l_j+l_i)^5.
\]
Use that singleton as the unit coefficient, so the three row variables range independently on the positive half-lines; their moment determinant is $4/\prod_{j\ne i}(1+l_j)^5$.
* Otherwise let $u_i=\prod_{j\ne i}l_j$. Denote these four quantities by $a',b',c',d'$ in order grouping the two equal-sign pairs. Define, with $A,B,C,D$ as inputs,
\[
 P(A,B,C,D)=S\big[S^4-4((AB+CD)E+(A^2+B^2)CD+(C^2+D^2)AB)\big],
\]
where $S=A+B+C+D,\ E=AB+CD+(A+B)(C+D)$. Then
\[
             \det M=\frac{4P(a',b',c',d')}{\prod_{i<j:\ a_i a_j<0}(l_i+l_j)^5}.
\]
For explicit verification take $a=(p,q,-r,-1)$, omitting the fourth coordinate and reversing the global sign if needed. The last of the three retained entries ranges from 0 to $(p u_1+q u_2)/r$. Integrating the three scalar exponentials shows that M is the Hessian at $(X,Y,Z')=(1+p,1+q,1-r)$ of
\[
       \frac1{Z'}\left(\frac1{XY}-
         \frac1{(X+Z'p/r)(Y+Z'q/r)}\right).
\]
Taking the determinant and clearing the factors $[(1+p)(1+q)(p+r)(q+r)]^5$ gives $4P(qr,pr,pqr,pq)$ by expansion. Equivalently the quartic in brackets in P has coefficients $1,4,8,16$ on monomial types $4,31,211,1111$, respectively, and coefficients $2$ on the two matched-pair squares $A^2B^2,C^2D^2$ and $6$ on all other type $22$ monomials. Thus it is coefficientwise at least $S^4/3$, a useful conditioning bound. Equalities with vanishing denominators in the intermediate Hessian are handled by continuity or ignored as null.

Sort the absolute coefficients and put $(l_0,l_1,l_2,l_3)=(1,x,xy,xyz)$, $0\le x,y,z\le1$. The remaining Jacobian is $x^2y$. There are seven sign choices up to reversal: the four singletons and the three pairs containing the first index. For a sign choice $\sigma$ set
\[
  V_\sigma=\prod_{i<j:\sigma_i\ne\sigma_j}(1+l_j/l_i).
\]
Every ratio here is a monomial. The weight $x^2y\det M/4$ is
\[
     W_\sigma=x^2 y (X_\sigma/V_\sigma)^5\,P_\sigma .
\]
In mask order $1,2,4,8,3,5,9$ (four bit masks, least significant bit first), the X values are $1,1,y,yz^2,y,1,1$. For the four singletons $P_\sigma=1$; for each of the other three masks use P on $xyz,yz,z,1$ grouped by signs. These are precisely the rational formulas after canceling monomial factors. Hence the integral is over a cube, against a nonnegative weight with no poles there, multiplied by $24/(64m_*)$ and summed over all seven masks **and all 24 permutations**.

## 2. Jensen bounds and cubature

Divide each of the three ratio axes into 20 equal cells. The signed vector a is separately affine in x,y,z within each mask. Consequently:
1. For the upper bound on the integral of $|a\cdot\lambda|$ use trilinear interpolation from the corners of each cube cell, by convexity. Accumulate at each grid corner the integral of $W_\sigma$ times its nonnegative trilinear hat. These are the arrays called tab below.
2. For the lower bound use on each cell $\left|(\int_{\rm cell}W_\sigma a)\cdot\lambda\right|$. The unsigned moments for the four coordinates before assigning signs are called mom.

For $\Gamma(q,v)$ integrate u exactly: when entries i,j of the signed vector (or its weighted moment) are assigned to $qu,q(1-u)$ and the other two h,k to $(1-q)/2\pm v$, put
\[
 e=\left|\tfrac q2(a_i+a_j)+\tfrac{1-q}2(a_h+a_k)+v(a_h-a_k)\right|,\qquad d=\tfrac q2|a_i-a_j|.
\]
The mean absolute value is $e+(d-e)_+^2/(2d)$ for $d>0$, and e for $d=0$. Reversing i,j gives the same answer, so sum the 12 ordered choices of h,k and multiply by two. For $M=\psi(0,0,1,-1)$ use $|a_h-a_k|$. This explains the coefficient $48/(64m_*)$ in the verifier.

The moments and hat integrals use 12-point Gauss–Legendre on each coordinate of each small cube. Here is a uniform error proof. In a single coordinate t, holding the others fixed, the integrand is a polynomial of degree at most 12 nonnegative on the small interval, times a reciprocal product of at most 20 factors $1+c t,\ 0\le c\le1$. Indeed the numerator degrees of W before including a hat or moment coordinate are at most 11 (for the second variable in the first two-pair case, $1+5+5=11$). Center each reciprocal product at the interval midpoint. Normalize its value at the midpoint to 1. Its Taylor polynomial of degree 11 differs by a relative error bounded by
\[
      (1+1/40)^{20}\frac{\binom{31}{12}40^{-12}}{1-32/(13\cdot40)}
         <2\cdot10^{-11};
\]
this bounds the absolute power-series tail by a geometric series and divides by a lower bound for the product. The polynomial integrand after this replacement has degree at most 23. Gauss–Legendre integrates that exactly. Positivity of the quadrature weights and of the true integrand bounds the quadrature/integral ratio between $(1-\epsilon)/(1+\epsilon)$ and its reciprocal for $\epsilon=2\cdot10^{-11}$ (zero integrals give zero). Apply independently in the three coordinates by positivity. Overall relative error is below $2\cdot10^{-10}$. This argument concerns only the moments and hats, **not** quadrature through any absolute-value singularity.

## 3. Arithmetic safety and check values

The included JavaScript uses binary64 round-to-nearest basic arithmetic, not estimated floating accuracy of a numerical integration package. Here are conservative error margins.
* For the six positive Gauss nodes and weights the decimals in the code are within $10^{-20}$ before binary conversion. The short rational check after the main code verifies this using the Legendre recurrence, root bracketing and the weight formula $2(1-z^2)/(144 P_{11}(z)^2)$. Markov's inequality gives $|P_{11}'|\le121$ on the interval (one may also use the sharper 66 or the explicit recurrence); the check below uses 121. For $\pi$ in the classical $m_*$ expression, $\pi$ in $(3.14159265358979,3.14159265358980)$ suffices.
* Use a relative error per rounding at most $2^{-52}$. Inputs to the positive cubature sums have relative error below $10^{-9}$: the affine cell coordinates and weights are within $10^{-13}$ relatively even after $1-z$ (all Gauss nodes below .982), and products and sums then propagate positive relative errors. For an explicit operation budget, expanding the powers and positive sums in one term of W times a hat or moment uses fewer than 300 factors/roundings along any resulting product, counting repeated dependencies with multiplicity (at most 20 reciprocal factors $1+c t$, with monomials of degree at most 3, at most 5 numerator inputs of degree at most 3 in P, and the remaining monomial factors). The only conditioning issue is the quartic subtraction; its two nonnegative operands are at most $S^4$ each and the difference at least $S^4/3$. Even $6((1+10^{-13})^{300}-1)$ leaves ample room. No nonzero positive products in these sums approach underflow: the cell coordinates and ratios are at least $.0004$ in the quadrature and the smallest one-axis weighted hat factors exceed $10^{-6}$. Each tab or mom entry sums at most $24^3$ nonnegative contributions. Including cubature error, each such entry therefore has relative error below $3\cdot10^{-9}$.
* For the final absolute averages, errors in the four signed coefficients can be bounded absolutely by $4\cdot10^{-9}$ times the corresponding corner or cell mass, using $|a_i|\le1$ and including the common normalization. The arguments have $\|\lambda\|_1\le4$ on the test rectangle, also for the edge-direction test. The absolute-value expectation is Lipschitz in these entries, so no relative precision of a cancelling dot product is needed. The total normalized mass over all permutations is at most $4\psi(e_1)<8.1$, since $\sum |a_i|\ge1$ and $\psi(e_1)=9/(256m_*)$ (or bound the same sum directly using the computed corner masses). The latter value follows by projecting three uniform barycentric rows to the opposite face: the radial factors have means $3/4$ and the normalized planar random-triangle mean is $1/12$. The absolute-average formula itself uses only absolute values, linear operations, and a quotient with $0\le(d-e)_+\le d$; cancellation in e or d incurs absolute error below $10^{-12}$ per unit of mass, by bounding the initial linear operations absolutely and using that the average is 1-Lipschitz in each of e and d. The nonnegative final sums have fewer than $8\cdot10^5$ terms each (including masks and ordered choices), with running magnitude below 40. Together these errors are less than $2\cdot10^{-6}$ in each output.
* The array actually used is $B_{ij}=10^{-6}(\lceil10^6 b_{ij}\rceil+10)$, with the integer ceiling in the run from the computed upper entries $b_{ij}$. Thus it is an upper bound even allowing the multiplication rounding. The run checks the unrounded entries are nonnegative, nondecreasing along each row and below 5.9. Only these properties and the pointwise upper bound are needed. For the triangular tail samples take the following two rows and subtract $10^{-5}$ from the first and add $10^{-5}$ to the second, entrywise; decimals shown include an additional rounding at $10^{-9}$. The edge-direction output is $3.448624838103$ before error allowance, hence below 3.45.

```
2.020678616 1.857394317 1.705610640 1.566677383 1.441893365 1.332601325 1.240206775 1.166214264 1.112195015 1.079745203 1.070482930 1.085943230 1.127479482 1.196043012 1.292004175 1.414621249 1.561348186
2.020678616 1.857765660 1.706199194 1.567384225 1.442635250 1.333311276 1.240859483 1.166789225 1.112687132 1.080218938 1.070987279 1.086518754 1.128117149 1.196748863 1.292691465 1.415251720 1.561724060
```

## 4. The finite profile run

The grid locations $s$ are integer numerators x divided by $n=128^2$. Comparisons of $h(s)$ with $k/1000$ use the sign of
\[
           1000x^3-k\,n(n^2+nx+x^2)
\]
computed exactly: each term is below $2^{53}$. For a bracketing pair, multiply the two nonnegative differences by the opposite denominators **after** the exact signed subtractions. This gives the two mixing weights after division by their sum, with no small-difference instability. For the chart with parameter $e=(2k+17)/2000$ put the common denominator for the horizontal variable $u=q/Q$ equal to $n\cdot48\cdot20000$; all cuts at hinge arguments and $q=i/48$ then have exact integer numerators. The half-cuts remain exact. The cap value at its final interval is computed using the ratio of exact differences $(1-u)/(1-s)$, bypassing the quotient on the flat part (in particular $s=1$). The primitive in (4) of the main proof is evaluated by trapezoidal sums of whole linear pieces plus the integral of the final partial linear piece, using its affine continuation for negative arguments.

All remaining rounding errors in each finite profile sum are less than $10^{-6}$, independently of the already padded upper grid:
1. Grid entries after integer rounding differ from their nominal rationals by less than $10^{-14}$. At most 72 whole-piece contributions per primitive have total magnitude at most 9; positive summation and the explicit linear partial piece give absolute error below $10^{-11}$ at a fixed argument. A possible rounding across a knot causes no jump, since the partial piece is evaluated at the rounded scaled argument and the primitive is continuous with slope of magnitude at most 6.
2. All heights, q values and interpolation parameters are within $10^{-12}$ absolutely: the integer comparisons above are exact, the mixing weights and cap ratios use positive operations with fewer than 50 factors or roundings, and the final affine combinations involve terms of magnitude at most 4. The slope bound and primitive errors thus give each U,V,Z of the slab formula error below $10^{-8}$ (fewer than 30 additions or multiplications on magnitudes below 40, using coefficients of size at most one for the interpolations). Widths are positive ratios from exact differences.
3. The sums have at most 100 positive-width slabs per profile and total width at most one, so even after the displayed slab weights and accumulation the claimed $10^{-6}$ margin suffices.

The 17 maxima before this last safety margin, rounded to six decimal places, are

```
.998999 .997613 .996011 .994251 .992397 .990514 .990149 .990671 .991054
.991246 .991280 .991141 .990813 .990349 .989892 .989214 .988654
```
The code requires all to be below .9991; hence the bound .99911 used in the main proof. The code is deterministic; it does not depend on root-finding for profile extrema, unknown profile smoothness or a tolerance-based determination of the supports.

## 5. Standalone replay

Use Node.js with binary64 basic arithmetic. The first routine also prints the unpadded gamma bounds in §3. Coefficient indices 0 through 3 in the formulas are zero-based throughout. The integer counts are checked in the last four lines.

```javascript

function coftab(N=20,Nq=48,Nv=48,T=72){
 const z0=[.12523340851146891547,.36783149899818019375,.58731795428661744730,.76990267419430468704,.90411725637047485668,.98156063424671925069],w0=[.24914704581340278500,.23349253653835480876,.20316742672306592175,.16007832854334622633,.10693932599531843096,.04717533638651182719]
 const x=[],a=[],b=[],J=N+1
 const P8=x=>x*x*x*x*x
 for(let i=0;i<N;i++)for(let k=0;k<12;k++){
  let h=k%6,t=(1+(k>=6?1:-1)*z0[h])/2
  x.push((i+t)/N);a.push(w0[h]*(1-t)/(2*N));b.push(w0[h]*t/(2*N))
 }
 let tab=Array.from({length:7},()=>new Float64Array(J**3)),mom=Array.from({length:7},()=>new Float64Array(4*J**3)), w=new Float64Array(7)
 const pair=(A,B,C,D)=>{
  const s=A+B+C+D,v=A*B+C*D, e=v+(A+B)*(C+D)
  return s*(s*s*s*s-4*(v*e+(A*A+B*B)*C*D+(C*C+D*D)*A*B))
 }
 for(let i=0;i<x.length;i++){
  const X=x[i], xx=1+X
  for(let j=0;j<x.length;j++){
   const Y=x[j], xy=1+X*Y, yy=1+Y, base=X*X*Y
   for(let k=0;k<x.length;k++){
    const Z=x[k], r=Z*Y*X,s=Z*Y,t=Z, zz=1+Z,yz=1+s,xyz=1+r
    w[0]=P8(1/(xx*xy*xyz))
    w[1]=P8(1/(xx*yy*yz))
    w[2]=P8(Y/(xy*yy*zz))
    w[3]=P8(Y*Z*Z/(xyz*yz*zz))
    w[4]=P8(Y/(xy*xyz*yy*yz))*pair(r,s,t,1)
    w[5]=P8(1/(xx*xyz*yy*zz))*pair(r,t,s,1)
    w[6]=P8(1/(xx*xy*yz*zz))*pair(r,1,s,t)
    let p=((i/12|0)*J+(j/12|0))*J+(k/12|0)
    for(let d=0;d<7;d++){
     let f=tab[d],Pi=base*w[d],ui=a[i]*Pi,vi=b[i]*Pi,u=ui*a[j],v=ui*b[j],l=vi*a[j],m=vi*b[j]
     let mm=mom[d],m0=(u+v+l+m)*(a[k]+b[k])
     mm[p*4]+=m0; mm[p*4+1]+=m0*X; mm[p*4+2]+=m0*X*Y; mm[p*4+3]+=m0*r
     f[p]+=u*a[k];f[p+1]+=u*b[k];f[p+J]+=v*a[k];f[p+J+1]+=v*b[k]
     f[p+J*J]+=l*a[k];f[p+J*J+1]+=l*b[k];f[p+J*J+J]+=m*a[k];f[p+J*J+J+1]+=m*b[k]
    }
   }
  }
 }
 const ids=[1,2,4,8,3,5,9]
 let ret=Array.from({length:Nq+1},()=>new Float64Array(T+1))
 const D=13/720-Math.PI**2/15015
 const arg=new Float64Array(4)
 for(let i=0;i<=N;i++)for(let j=0;j<=N;j++)for(let k=0;k<=N;k++){
  let p=(i*J+j)*J+k
  const fav=[1,i/N,i*j/N/N,i*j*k/N/N/N]
  for(let d=0;d<7;d++){
   let f=tab[d][p]*48/(64*D),id=ids[d]
   for(let a=0;a<4;a++)arg[a]=(id&(1<<a))?fav[a]:-fav[a]
   for(let a=0;a<4;a++)for(let b=0;b<4;b++)if(a!=b){
    let h=0;while(h==a||h==b)h++
    let g=6-a-b-h
    let l=(arg[h]+arg[g])/2,u=Math.abs(arg[h]-arg[g])/2,E=(arg[a]+arg[b])/2,dv=(arg[a]-arg[b])/Nv
    for(let m=0;m<=Nq;m++){
     let e=(m*l+(Nq-m)*E)/Nq,W=m*u/Nq,rr=ret[m]
     for(let v=0;v<=T;v++){
      let m0=Math.abs(e+dv*v)
      rr[v]+=f*(m0<W?m0+(W-m0)*(W-m0)/(2*W):m0)
     }
    }
   }
  }
 }
 let gi=Array.from({length:17},()=>0),gu=Array.from({length:17},()=>0),M=0
 for(let i=0;i<=N;i++)for(let j=0;j<=N;j++)for(let k=0;k<=N;k++){
  let p=(i*J+j)*J+k
  const fav=[1,i/N,i*j/N/N,i*j*k/N/N/N]
  for(let d=0;d<7;d++)for(let sig=0;sig<2;sig++){
   let f=48/(64*D)*(sig?tab[d][p]:1),id=ids[d]
   for(let a=0;a<4;a++)arg[a]=((id&(1<<a))?1:-1)*(sig?fav[a]:mom[d][p*4+a])
   for(let a=0;a<4;a++)for(let b=0;b<4;b++)if(a!=b){
    let h=0;while(h==a||h==b)h++
    let g=6-a-b-h
    let l=(arg[h]+arg[g])/2,u=Math.abs(arg[h]-arg[g])/2,E=arg[a]
    if(sig)M+=f*Math.abs(arg[a]-arg[b])
    for(let m=0;m<=16;m++){
     let e=Math.abs((m*l+(16-m)*E)/16),W=m*u/16
     ;(sig?gu:gi)[m]+=f*(e<W?e+(W-e)*(W-e)/(2*W):e)
    }
   }
  }
 }
 return [M,gi,gu,ret.map(x=>Array.from(x))]
 
}

function certificate(W){
 const n=128**2, p=48, QD=n*48*20000, H=QD/n, Nq=48,Nv=48
 const B=W.map(r=>r.map(x=>Math.ceil(x*1e6)/1e6+.00001))
 const integ=B.map(r=>{let b=[0];for(let j=0;j<72;j++)b.push(b[j]+(r[j]+r[j+1])/96);return b})
 const I=(i,v)=>{
   if(v<=0)return v*B[i][0]
   let u=v*Nv,j=Math.floor(u),t=u-j
   if(j>=72)throw Error('height overflow')
   return integ[i][j]+t*(B[i][j]*(1-t/2)+B[i][j+1]*t/2)/48
 }
 const P=Array.from({length:129},(_,i)=>n-(128-i)**2)
 const D=x=>n*(n*n+x*n+x*x), test=(x,k)=>1000*x*x*x-k*D(x)
 let got=[],calls=0
 for(let k=54;k<334;k+=17){
  let e=(2*k+17)/2000, J=n*(20000+7*(2*k+17)), R=(1+.7*e)**2
  let best=0,arg=[]
  function run(s,t,u,v){
   calls++
   const hs=s*H,ht=t*H,r=R*n*n/(n*n+s*n+s*s),z=R*n*n/(n*n+t*n+t*t)
   function L(y){return u*r*(y<=hs?1:(QD-y)/(QD-hs))+v*z*(y<=ht?1:(QD-y)/(QD-ht))}
   function A(y){return R*((1-2*e)+(3*e-1)*(y/QD))*.5}
   let acc=0
   function slab(i,l,h){
    const t0=(l-i*J)/J,t1=(h-i*J)/J,q0=l/(48*J),q1=h/(48*J)
    let a=A(l),b=A(h),x=L(l)-a,y=L(h)-b
    let u0=I(i,a)+I(i,x),u1=I(i,b)+I(i,y),w0=I(i+1,a)+I(i+1,x),w1=I(i+1,b)+I(i+1,y)
    let U=u0+(w0-u0)*t0,V=u1+(w1-u1)*t1,Z=u0+(w0-u0)*t1+u1+(w1-u1)*t0
    acc+=(h-l)/(96*J)*(q0*(3*U+Z+V)+q1*(U+Z+3*V))
   }
   for(let i=0;i<48;i++){
    let left=i*J,rt=Math.min((i+1)*J,QD)
    if(left>=rt)break
    for(let b of [hs,ht,QD]){
      let h=Math.min(b,rt)
      if(left<h){let m=(left+h)/2;slab(i,left,m);slab(i,m,h);left=h}
    }
   }
   if(acc>best){best=acc;arg=[s,t,u,v]}
  }
  for(let s of P){
   if(test(s,k+17)>0)continue
   if(test(s,k)>=0)run(s,s,1,0)
   for(let t of P)if(t>s&&test(t,k)>=0)for(let l of [k,k+17])if(test(s,l)<=0&&test(t,l)>=0){
    let u=test(t,l)*D(s),v=-test(s,l)*D(t)
    run(s,t,u/(u+v),v/(u+v))
   }
  }
  got.push([k,best,...arg])
 }
 return [calls,got]
}

const [M,lo,hi,W]=coftab()
for(let r of W)for(let j=0;j<=72;j++){
 if(r[j]<0||r[j]>5.9||(j&&r[j-1]>r[j]))throw Error('grid')
}
if(M>=3.449)throw Error('M')
const [calls,rows]=certificate(W)
if(calls!==119416||rows.some(r=>!(r[1]<.9991)))throw Error('profiles')
console.log(M,lo,hi,calls,rows)

```

Optional exact check of the Gauss literals (Python 3):

```python

from fractions import Fraction as F
def leg(x):
 a,b=1,x
 for k in range(2,13):a,b=b,((2*k-1)*x*b-(k-1)*a)/k
 return a,b
nodes='12523340851146891547 36783149899818019375 58731795428661744730 76990267419430468704 90411725637047485668 98156063424671925069'.split()
wt='24914704581340278500 23349253653835480876 20316742672306592175 16007832854334622633 10693932599531843096 04717533638651182719'.split()
for xx,ww in zip(nodes,wt):
 x,w=F(int(xx),10**20),F(int(ww),10**20)
 a,b=x-F(1,10**20),x+F(1,10**20)
 assert leg(a)[1]*leg(b)[1]<0
 for i in range(60):
  c=(a+b)/2
  if leg(a)[1]*leg(c)[1]<0:b=c
  else:a=c
 z=abs(leg(a)[0]); eps=121*(b-a)
 assert w-F(1,10**20)<2*(1-b*b)/(144*(z+eps)**2)<=2*(1-a*a)/(144*(z-eps)**2)<w+F(1,10**20)

```
