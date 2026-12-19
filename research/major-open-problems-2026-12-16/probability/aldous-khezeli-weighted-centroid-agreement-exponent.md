# A weighted-centroid split gives a random-cladogram agreement exponent above 0.45

Let \(T_n,T_n'\) be two independent uniform unrooted binary trees with the same \(n\) distinct leaf labels. A common agreement subtree is the tree induced by a subset of the labels (take the minimal spanning subtree and suppress degree-two vertices), with the same induced tree in both inputs. Write \(A_n\) for the largest possible number of its leaves. There is a fixed \(\beta>9/20\) and a recursive agreement algorithm with output \(L(n)\) such that
\[
 c n^\beta\le {\mathbb E}L(n)\le Cn^\beta,\qquad {\mathbb E}L(n)^2\le Cn^{2\beta},\qquad
 \lim_{\epsilon\downarrow0}\limsup_{n\to\infty}\Pr(L(n)\le\epsilon n^\beta)=0.
\tag{1}
\]
For every fixed \(0<\alpha<\beta\), the lower failure \(\Pr(L(n)<n^\alpha)\) is \(O_\alpha(n^{-c_\alpha})\) for some \(c_\alpha>0\). In particular \({\mathbb E}A_n\ge c n^\beta\), and \(\Pr(A_n<n^{9/20})=O(n^{-c_0})\) for some \(c_0>0\). The implicit exponent is the Perron root equation (5) below; the strict test at \(9/20\) is certified by rational interval sums, not a Monte Carlo estimate. The assertion is a better lower bound for \(A_n\), not an upper bound or a determination of its exponent.

**Scope and priority.** [Aldous's 2003 open-problem posting](https://www.stat.berkeley.edu/~aldous/Research/OP/substructures.html) asks for the growth in this independent uniform model. The same page gives an approximately \(0.45\) *heuristic* for recursive matching of ordinary centroids. [Aldous, SIAM J. Discrete Math. 36 (2022), §4.2](https://arxiv.org/pdf/2006.10545#page=21) explains why that heuristic ignores previously marked leaves; it was not a lower bound. Aldous proved the \((\sqrt3-1)/2\) lower exponent, and [Khezeli, SIAM J. Discrete Math. 38 (2024), Theorem 1.1, §3 and (1.4)](https://arxiv.org/pdf/2208.05148v2) obtained \(0.4464<\beta_K<0.4465\) using an unweighted centroid in one-mark states and a path semi-centroid in two-mark states. That two-type construction, its independent-branch mechanism, as well as a separate exact-scale analysis of the original algorithm, are not new here. The change below is a macroscopic weight on the inherited mark, with a different analytically certified exponent and a resulting improvement for the *optimal* MAST lower bound. Targeted searches for more recent lower exponents and weighted centroid agreement algorithms did not locate this bound. The sub-square-root upper bound of [Budzinski–Sénizergues, Theorem 1](https://arxiv.org/pdf/2304.00905#page=2) remains separate; this is not a new answer to Aldous 2022's upper-bound Open Problem 2.

## 1. Weighted split with the same exact recursive law

Use either one or two distinguished leaves in both inputs, with the same distinguished labels in both. Let \(m\) be the number of ordinary labels. Marks are retained throughout but are not counted. For \(m\le1\) the induced tree on the marks and the ordinary labels is unique, so retain all ordinary labels. At a split, each branch receives a new common port leaf at the cut. In each pair of matched branches restrict to all its marks and the intersection of its ordinary labels. Recurse in each slot, then glue all the ports at the parent split (omit port-only branches and suppress degree-two vertices). This is the gluing scheme of Khezeli §3.1: the returned tree is an actual agreement subtree by induction, and its number of ordinary labels is the sum of the three child outputs.

**Type 1, one mark:** Give each ordinary leaf weight \(1\) and give the inherited marked leaf weight \(wm\), where \(w=7/10\). This is only a weight for choosing the cut, not extra labels or extra marks. Split at the weighted centroid, so each branch has at most half the total weight. Set \(a=(1-w)/2=3/20\), \(b=(1+w)/2=17/20\). Thus the marked branch has \(l\le am\) ordinary leaves and the unmarked branches have sizes \(p,q\le bm\). In an exact-half tie choose the centroid farther from the mark, so equality is allowed only on the marked side: \(l\le am,\ p,q<bm\). To see well-definedness, for \(m\ge2\) every individual leaf has strictly less than half the total weight. Moving toward a component of more than half the mass must terminate at an internal vertex, since the finite tree cannot traverse an edge both ways. Two centroids can only be the two ends of a half-half edge: at intermediate internal vertices along any longer candidate connection a third branch has positive mass. After the prescribed tie-break this is the unique vertex satisfying the stated conditions. Match the two unmarked slots in increasing order of size, with a fresh independent fair order in a size tie. These slots become type 1, and the marked slot becomes type 2.

**Type 2, two marks:** Keep Khezeli's semi-centroid: choose the vertex on the oriented path from first to second mark where the ordinary mass first reaches half, so the two path-side ordinary sizes satisfy \(l<m/2,\ r\le m/2\), and the off-path size is \(o=m-l-r\ge1\). Such a vertex is unique since every off-path branch adds positive mass. Match these three slots by the inherited mark on each side and the unmarked slot. The two sides become type 2, and the off-path slot becomes type 1. The only possible transition keeping the full ordinary size is type 2 to type 1; each type 1 step strictly shrinks for \(m\ge2\).

For type 1, given the ordered sets of ordinary leaf labels, any three child shapes with their prescribed marks glue back to exactly one parent whose prescribed weighted split returns them: centroid eligibility and the tie-break are conditions on the three sizes alone. When the two unmarked sizes tie, the probability of the specified order is \(1/2\), independent of shapes. This is the same bijection as Khezeli Lemma 2.5, now on the weighted domain. The type 2 class is his unchanged Lemma 2.2. Therefore, conditional on the sizes, the partitions of the ordinary labels are uniform ordered partitions. Conditional on the actual ordered sets in **both** parents, the child shapes of both parents are independent, each uniform on its prescribed label set plus marks. Restriction to intersections depends only on these conditioned sets and preserves uniformity: deleting an unwanted leaf has the same number of edge-insertion preimages for every smaller tree, and iteration proves this for all restrictions. In particular these independence claims hold for subsequent splits after revealing sets, without revealing shape inside any unexplored child.

## 2. A power-rate approximation to the offspring matrix

Write \(a_j=4^{-j}\binom{2j}{j}\) for \(j\ge0\). On the weighted type 1 domain \(1\le p\le q<bm,\ 0\le l\le am,\ l+p+q=m\), the exact probabilities are
\[
 \Pr(l,p,q)=\frac{\xi m a_l a_{p-1}a_{q-1}}{2pq\,a_{m-1}},
 \qquad \xi=1\ (p<q),\quad \xi=\tfrac12\ (p=q).
\tag{2}
\]
Indeed the branch counts in this order are \((2l-1)!!,(2p-3)!!,(2q-3)!!\), with \((-1)!!=1\); multiply their product by the ordinary-label multinomial and \(\xi\), then divide by \((2m-3)!!\). For type 2 the corresponding probabilities are
\[
                  \Pr(l,r,o)=\frac{a_l a_r a_{o-1}}{2o\,a_m}
\tag{3}
\]
on the domain specified in §1 (the two side counts include two marks, the off-path child one). By Stirling the limiting type 1 fractions \(X=l/m,Y=p/m,Z=q/m\) have joint density \((2\pi)^{-1}x^{-1/2}(yz)^{-3/2}\) in two simplex coordinates on
\[
  x+y+z=1,\quad 0<x<a,\quad 0<y\le z<b.
\]
The type 2 limiting fractions \((P,Q,O)\) have density \((2\pi)^{-1}(pq)^{-1/2}o^{-3/2}\) on \(p,q\in(0,1/2),\ o=1-p-q>0\). Here and below a probability-one omission of boundary lines is harmless.

For clarity, these limits and their moment approximation do not lose mass on the boundary. Uniformly for \(m^{-1}\le\delta\le\delta_0\) with \(\delta_0>0\) small enough, the probability under (2) or (3) that any fraction is at most \(\delta\) is \(O(\sqrt\delta)\). In (2), a small unmarked size \(p\) forces the other two sizes to be bounded below by constants times \(m\), with at most \(p+1\) choices for the marked size since \(l+q=m-p,\ l\le am,\ q<bm\). The point probability is \(O(m^{-1/2}p^{-3/2})\), so summing gives \(O(\sqrt\delta)\); \(q\) small is included since \(p\le q\). A small \(l\) forces both \(p,q\) to be at least \(am-l\), and there are at most \(m\) choices at each \(l\). The point probability is \(O(m^{-3/2}(l+1)^{-1/2})\), again giving \(O(\sqrt\delta)\). In (3), a small \(o\) forces \(l,r\) comparable to \(m\) with \(O(o+1)\) choices at each \(o\), and the bound is \(O(m^{-1/2}o^{-3/2})\) per point. A small \(l\) forces \(o\) comparable to \(m\), and the bound at a point is \(O(1/[m\sqrt{l+1}\sqrt{r+1}])\); sum first over \(r\le m/2\). The same estimates hold with sums replaced by integrals for the proposed densities.

On all three fractions at least \(\delta\), Stirling's \(a_j=(\pi j)^{-1/2}(1+O(j^{-1}))\) gives the mesh densities with relative error \(O((m\delta)^{-1})\). For each fixed \(0<s<1\), the densities times the \(s\)th power of any coordinate, as well as their first derivatives, are \(O_s(\delta^{-6})\) there. The rectangular Riemann-sum error, including \(O(m)\) boundary squares and the sorted tie line, is \(O_s(m^{-1}\delta^{-6})\). Taking \(\delta=m^{-1/20}\) proves an \(O_s(m^{-1/40})\) moment error, as well as normalization of both densities (apply the same argument to the constant test). For matched child ordinary size \(D_j\), given the sizes \(k_j,k_j'\) in the two parents the intersection is hypergeometric of mean \(k_j k_j'/m\) and variance \(O(m)\). Since \(|u^s-v^s|\le |u-v|^s\) on \([0,1]\), replacing \(D_j/m\) by that product of fractions costs \(O(m^{-s/2})\). The parent sizes are independent. This proves uniform for each type at fixed \(s\) that the moments of \((D_j/m)^s\) converge to the squared corresponding single-tree limiting moments, with error
\[
                         O_s(m^{-c_s}),\qquad c_s=\min(1/40,s/2).
\tag{4}
\]

Define
\[
 M(s)=
 \begin{pmatrix}
  (\mathbb EY^s)^2+(\mathbb EZ^s)^2&(\mathbb EX^s)^2\\
  (\mathbb EO^s)^2&2(\mathbb EP^s)^2
 \end{pmatrix},
 \qquad
                         \rho(M(\beta))=1 .
\tag{5}
\]
All entries are positive and strictly decreasing in \(s\), so the Perron root is strictly decreasing (test against a positive Perron vector at the earlier exponent), and continuous. It is \(3\) at \(s=0\) (each row sums to three). At \(s=1/2\) each row sums to less than \(1\), by strict Jensen on the nonconstant fractions whose expectations sum to \(1\). Thus (5) has a unique solution in \((0,1/2)\).

## 3. Exact-scale and probability transfer

Let \(\mathcal T f(i,m)=\mathbb E\sum_j f(i_j,D_j)\), setting \(f(i,0)=0\). If \(h_s>0\) is the Perron vector of (5), (4) gives
\[
 \mathcal T[h_s(i)m^s]=\rho(M(s))h_s(i)m^s+O_s(m^{s-c_s}).
\]
Choose \(0<\eta<\min(c_\beta,\beta)\) and let \(\gamma=\beta-\eta\). For a sufficiently small fixed \(d>0\), the two positive tests \(h_\beta(i)m^\beta-dh_\gamma(i)m^\gamma\) and \(h_\beta(i)m^\beta+dh_\gamma(i)m^\gamma\) are respectively super- and subsolutions for \(\mathcal T\) at all large \(m\). Indeed the order-\(m^\gamma\) term has multiplier \(\rho(M(\gamma))>1\) and dominates all error at order \(m^{\beta-c_\beta}\). The expected size satisfies the exact sum recursion. Induct first in size and then in type 1 before type 2, scaling the two tests to handle the finitely many starting sizes. The expectation is positive for every \(m\ge1\) since identical parents and matching tie choices return all ordinary labels with positive probability. This proves the matching first moments in (1). In the second-moment recursion, the off-diagonal terms are \(O(m^{2\beta})\) by the first moment bound and conditional independence given the ordered sets. Since \(2\beta<1\) and \(\rho(M(2\beta))<1\), the positive Perron test at \(2\beta\), multiplied by a sufficiently large constant, absorbs this off-diagonal bound. The same induction proves the second moment in (1).

Hence uniformly at both types and all large \(m\) there is probability at least \(p_0>0\) to return \(c_1m^\beta\), by Paley–Zygmund. At any fixed depth \(h\) the \(3^h\) child sizes are all at least \(\zeta m\) with probability arbitrarily near one for small enough \(\zeta>0\) and then large \(m\). This follows by the strictly positive limiting fractions, independent shapes once sets are exposed, and hypergeometric concentration, iterated through a fixed finite set of nodes. Given those sets the \(3^h\) continuations are independent, and the chance none returns \(c_1(\zeta m)^\beta\) is at most \((1-p_0)^{3^h}\). This proves the tightness assertion by first taking \(h\) large.

For the polynomial assertion, start at type 1 and follow the sorted **larger unmarked** child, again type 1. In each individual parent its size is at least \((1-a)m/2>m/4\). Its intersection in the two is at least \(m/32\) except with conditional probability \(O(m^{-1})\) by hypergeometric variance and mean at least \(m/16\). At each such split the marked-side child has size at least \(\delta_1 m\) with some fixed positive probability uniformly for all large \(m\), by its positive limiting fraction in (4) and the split convergence. Given all three child sets, that marked-side pair and the larger-unmarked continuation are independent. Test the marked-side output for at least \(c_1(\delta_1 m)^\beta\), which succeeds with a fixed positive conditional probability after averaging the currently revealed split. It is not necessary to assume unconditional independence of test successes. With \(\alpha/\beta<\tau<1\), perform \(\lfloor(1-\tau)\log m/\log 32\rfloor\) tests along this backbone. Until an exceptional small-backbone step, all current sizes are at least \(m^\tau\), so a success implies output at least \(m^\alpha\) for large \(m\). Reveal the current sets and the marked-side result, without revealing the next backbone shapes. Iterated conditional failure is geometric in the number of tests, while the union of small-backbone-step errors is \(O(m^{-\tau}\log m)\). For an initial type 2, take its off-path type 1 child: for any small fixed \(\nu>0\), (3) and the tail bound show that its two constituent sizes exceed \(m^{1-\nu}\) except with probability \(O(m^{-\nu/2})\). The intersection then exceeds \(\tfrac12 m^{1-2\nu}\) except with probability \(O(m^{-(1-2\nu)})\), by variance at most the conditional mean. Apply the type 1 bound at \(\alpha'<\beta\) with \((1-2\nu)\alpha'>\alpha\). For the unrooted pair on \(n\) actual labels initially distinguish a common prescribed label, so \(m=n-1\); the algorithm's ordinary output is bounded by the unrooted \(A_n\). Both common-mark initial types satisfy (1). When passing from \(m=n-1\) to a threshold \(n^\alpha\), first use the bound with any strictly larger exponent below \(\beta\). No optimal upper exponent is asserted.

## 4. Certifying that the exponent is strictly larger than \(9/20\)

All integrals below are with \(s=9/20\). In type 1, integrating the two unmarked branches at \(Y+Z=1-x\) gives the marked density
\[
 f_X(x)=\frac{w+x}{\pi(1-x)^2\sqrt{x\,b\,(a-x)}}\quad (0<x<a).
\]
For example, integrate \(Y\) from \(a-x\) to \((1-x)/2\) using the derivative of \((2Y-1+x)/\sqrt{Y(1-x-Y)}\). Let \(u(t)=4t^2/(1+t^2)^2\) on \(0\le t\le1\) (increasing), and substitute \(x=a u(t)\) to obtain
\[
 \mathbb EX^s=\frac4{\pi\sqrt b}\int_0^1
  \frac{(a u(t))^s(w+a u(t))}{(1-a u(t))^2(1+t^2)}\,dt .
\tag{6}
\]
For a fixed unmarked size \(y\) the antiderivative of \(x^{-1/2}(1-y-x)^{-3/2}\) is \(2\sqrt{x/(1-y-x)}/(1-y)\). If that size is the smaller branch, the marked interval is \([\max(0,a-y),\min(a,1-2y)]\), with \(0<y<1/2\). If it is the larger branch, the interval is \([\max(0,1-2y),a]\), with \(b/2<y<b\). Define
\[
 A(y)=\frac{y^{s-3/2}\sqrt{a/(b-y)}}{1-y},\qquad
 B(y)=\frac{y^{s-2}\sqrt{1-2y}}{1-y}.
\]
It follows that \(\mathbb EY^s=I+J+K\) and \(\mathbb EZ^s=L-K+G\), where
\[
\begin{aligned}
 I&=\frac{2a^{s+1/2}}{\pi}\int_0^1
 \frac{t^{2s}\,dt}{b\sqrt{a(b-y)}+(b-y)\sqrt{b(a-y)}},\quad y=at^2,\\
 J&=\frac1\pi\int_a^{b/2} A(y)dy,\qquad K=\frac1\pi\int_{b/2}^{1/2} B(y)dy,\qquad
 L=\frac1\pi\int_{b/2}^{1/2} A(y)dy,\\
 G&=\frac{2\sqrt{a(b-1/2)}}{\pi}
       \int_0^1 \frac{z^{s-3/2}}{1-z}\,dt,\quad z=b-(b-1/2)t^2.
\end{aligned}
\tag{7}
\]
For \(I\) the small-branch radical difference for \(y<a\) is \(\sqrt{a/(b-y)}-\sqrt{(a-y)/b}\); rationalizing it with difference of squares \(y(1-y)/[b(b-y)]\) and then putting \(y=at^2\) gives the bounded integrand in (7). For \(G\) the substitution removes the inverse square-root at \(b\).

In type 2 a path-size marginal is \(\{\pi(1-p)\sqrt{p(1-2p)}\}^{-1}\) for \(0<p<1/2\), by integrating the other path-size from \(0\) to \(1/2\). Hence
\[
 \mathbb EP^s=\frac{2\sqrt2}{\pi}\int_0^1
       \frac{(u(t)/2)^s\,dt}{(1-u(t)/2)(1+t^2)}.
\tag{8}
\]
The off-size density is \(o^{-3/2}\arcsin(o/(1-o))/\pi\) for \(o<1/2\) and \(o^{-3/2}/2\) for \(o\ge1/2\): integrate the two path masses of fixed sum \(1-o\), constrained to be at most \(1/2\) each. Interchanging its nonnegative moment integral with the arcsine integral gives
\[
 \mathbb EO^s=\frac{1}{\pi}\int_0^1\frac{dv}{\sqrt{1-v^2}}
                 \int_{v/(1+v)}^1 o^{s-3/2}\,do .
\]
At \(s=9/20\) put \(v=2t^2/(1+t^4)\). Then \(dv/\sqrt{1-v^2}=4t\,dt/(1+t^4)\) and \(v/(1+v)=2t^2/(1+t^2)^2\), so
\[
 \mathbb EO^s=\frac{80}{\pi 2^{1/20}}\int_0^1
       \frac{(1+t^2)^{1/10} t^{9/10}}{1+t^4}\,dt-10 .
\tag{9}
\]
The subtraction uses \(\int_0^1 t/(1+t^4)dt=\pi/8\).

On \(65{,}536\) equal boxes per displayed one-dimensional integral, rational outward interval evaluation gives these lower and upper bounds:
\[
\begin{array}{c|cc}
 &\text{lower}&\text{upper}\\\hline
 \mathbb EX^s&.301809883039&.301822618550\\
 \mathbb EY^s&.407344469624&.407358132108\\
 \mathbb EZ^s&.870523164359&.870545219074\\
 \mathbb EP^s&.530375381525&.530398729494\\
 \mathbb EO^s&.607492000938&.607990219461
\end{array}
\]
For \(h=(1,843/1000)^{\mathsf T}\), these bounds with (5) give
\[
 (M(9/20)h-h)_1 \ge .000528296854,\qquad
 (M(9/20)h-h)_2 \ge .000315035624 .
\tag{10}
\]
A positive left Perron vector, dotted with (10), gives \(\rho(M(9/20))>1\). This proves the strict exponent claim. For reproducibility a standalone certificate follows. It uses intervals scaled by \(10^{12}\), floors lower arithmetic and ceilings upper arithmetic, and encloses all function values in each box, not just quadrature nodes. The only floating computation is an initial guess for an integer root; both comparisons determining its floor are exact. The \(\pi\) enclosure follows e.g. by the first twelve alternating terms in each arctangent of Machin's formula.

```js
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
```
