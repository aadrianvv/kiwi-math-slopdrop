# The height of the multidimensional continuum cascade

Research proof, 18 December 2026. This gives the leading speed, logarithmic centering and tight fluctuations in [Foss and Konstantopoulos, *Limiting Properties of Random Graph Models with Vertex and Edge Weights*, J. Stat. Phys. 173 (2018), §6 Question 1](https://doi.org/10.1007/s10955-018-2080-3), and its extension to every dimension. It does not assert convergence to a specific fluctuation distribution.

**Theorem.** Start a directed continuum cascade at \(0\) in \(\mathbb R_+^d\), \(d\ge2\), giving every reached vertex an independent unit-intensity Poisson set of children at positive coordinate displacements. Let \(H(x_1,\ldots,x_d)\) be the longest number of edges in a path contained in \(\prod[0,x_i]\). Its law depends only on the volume. With \(t=(\prod x_i)^{1/d}\) tending to infinity,
\[
 H(x_1,\ldots,x_d)= e t-\frac{d+2}{2d}\log t+O_{\mathbb P}(1). \tag{1}
\]
Along the diagonal \(H(t,\ldots,t)/t\to e\) almost surely. In the literal planar problem this is \(e\sqrt{xy}-\log\sqrt{xy}+O_{\mathbb P}(1)\). 

## 1. Tree representation and spine

There is a natural measurable interpretation of the independent outgoing Poisson processes in the published problem: expose the descendants of the root successively, using independent processes on the countable genealogical tree. Conditional on all previously exposed generations, child positions are diffuse, and countably many independent Poisson offspring lists have no collisions almost surely, neither with previously exposed vertices nor with one another. Thus the reached graph is this tree, with no extra identifications; all ancestral coordinates increase. The longest path in any bounded box is finite almost surely, since its expected number of length-\(n\) paths is \((\prod x_i)^n/(n!)^d\), which tends to zero. Positive diagonal volume-preserving coordinate transformations preserve the child laws and give the shape assertion in distribution.

Scale each physical displacement by \(e\). If \(X(u)\) is the scaled position of a particle \(u\) at generation \(j\), put
\[
 V(u)=\sum_{i=1}^d X_i(u)-dj,\qquad D(u)=P_LX(u),\qquad
 L=\{z:\textstyle\sum_i z_i=0\}.
\]
The function \(g(z)=d\max_i z_i\) on \(L\) satisfies \(c_d\|z\|\le g(z)\le d\|z\|\). Let
\[
 M_n=\min_{|u|=n}\{V(u)+g(D(u))\}.
\]
The minimum exists, since any given bounded rectangle contains only finitely many vertices from a fixed generation almost surely (the same finite first moment); there are vertices in every generation. We have
\[
 H(t,\ldots,t)\ge n \quad\Longleftrightarrow\quad M_n\le d(et-n). \tag{2}
\]

A scaled child displacement has Poisson intensity \(e^{-d}\,dx\) on the positive orthant, so multiplying by \(e^{-(\sum_i x_i-d)}\) gives the joint density of independent \(\mathrm{Exp}(1)\) coordinates. Repeated Campbell integration therefore gives the many-to-one identity
\[
 E\sum_{|u|=n}f((V(u_j),D(u_j))_{j\le n})
 = E\!\left[e^{V_n}f((V_j,D_j)_{j\le n})\right]. \tag{3}
\]
On the right the independent spine steps are obtained by taking \(d\) independent exponentials at each time, subtracting \(d\) from their sum for the \(V\)-step and projecting to \(L\) for the \(D\)-step. Write \(J_i\) for the uncentered sum in step \(i\). Then \(J_i\) is gamma with shape \(d\), rate one. Conditional on all the \(J_i\), the lateral steps are independently \(J_i Z_i\), where \(Z_i\) has the centered uniform law on the \((d-1)\)-dimensional coordinate simplex. This is the standard gamma-simplex change of variables.

Put \(q=d-1\) and \(\kappa=(q+3)/2\). We will prove \(\{M_n-\kappa\log(n+1)\}\) is tight.

## 2. Two elementary estimates for the spine

We use flat one-sided ballot survival \(C(1+h)/\sqrt{m+1}\) for a centered one-dimensional finite-variance walk started at height \(h\ge0\), in either sign. We also use \(C/\sqrt{m+1}\) for remaining below \(C_0\log(1+j)\) through time \(m\). These are [Mallein, *Maximal displacement in a branching random walk through interfaces*, Theorem 3.3 and corrected Lemma 3.6](https://arxiv.org/pdf/1305.6201#page=14), applied to the centered gamma walk and its negative; \(\log(1+j)=O(j^{1/4})\). A sum over \(m\) gamma increments has density bounded by \(C/\sqrt{m}\), directly from the gamma density and Stirling. Splitting a bridge into thirds therefore gives the flat killed endpoint bound
\[
 P_h(\min_{j\le m}V_j\ge0,\ V_m\in[w,w+1])
 \le C(1+h)(1+w)(m+1)^{-3/2},\qquad h,w\ge0. \tag{4}
\]
Indeed the first third and the reversed last third each pay one-sided survival (the last starts within height \(w+1\)); condition on both outer thirds and pay the middle gamma interval bound. Short times are absorbed in the constant. The same estimate is uniform under scales in a fixed compact positive interval.

Also, conditional on longitudinal lengths \(J_1,\ldots,J_m\), if at least \(c m\) are in \([1,2]\), the sum of the lateral steps has density bounded by \(C(m+1)^{-q/2}\) for \(m\) sufficiently large. To see this, the characteristic function \(\varphi\) of a uniform full-dimensional simplex in \(L\) satisfies \(|\varphi(\xi)|\le e^{-c_1|\xi|^2}\) near zero by its positive covariance, is strictly less than one in modulus elsewhere, and is \(O(1/|\xi|)\) at infinity by integrating a derivative in the \(\xi\) direction over the simplex. These bounds hold uniformly for \(\varphi(r\xi)\), \(1\le r\le2\). Bounding the other factors by one, split the Fourier integral into a fixed small ball, a fixed annulus, and the remaining region: the resulting bound is \(C m^{-q/2}\). The event of too few such lengths has probability \(O(e^{-c_2m})\), also when their gamma rate lies in a small fixed neighborhood of one, by binomial Chernoff. We use a trivial probability bound for short pieces, where no conditional density is required.

## 3. Upper probability of an unusually early corner hit

Fix \(A\ge0\) and define the longitudinal barrier
\[
 h_j=\kappa\log\frac{n+1}{n-j+1}-A,\qquad 0\le j\le n.
\]
Any particle with \(V(u)+g(D(u))\le h_n\) has a first longitudinal crossing at some \(1\le j\le n\). The \(V\)-step is \(\ge-d\) and \(h_j-h_{j-1}\le\kappa\log2\), so at its crossing \(v=V_j\in[h_j-C_d,h_j]\). The associated tilted spine event has probability at most
\[
 C(1+A)(j+1)^{-3/2}. \tag{5}
\]
For the first third use survival above \(-A\). In the reversed last third, the reversed increment sums are at most \(h_j-h_{j-r}\le\kappa\log(1+r)\) for \(r\ge1\), since the earlier position was above the barrier and the crossing position is at most \(h_j\). Use the curved survival estimate, then the middle local bound for the crossing interval of fixed length. Both thirds are independent before the middle is integrated. Very short \(j\) are covered by enlarging the constant.

Let \(m=n-j\), and let \(p_m(z;b)\) be the probability that a fresh descendant tree from lateral state \(z\) reaches a generation-\(m\) target \(V_m+g(z+D_m)\le b\), with zero initial longitudinal coordinate. For the crossing state, \(b=h_n-v\le\kappa\log(m+1)+C_d\), independently of \(A\). A first moment using (3) yields
\[
 p_m(z;b)\le \min\{1,e^b E e^{-g(z+D_m)}\}.
\]
The same inequality holds for \(m=0\), with \(D_0=0\). The lateral step is centered and has a moment generating function in a neighborhood of zero in every direction. Exponential Chernoff on finitely many fixed coordinates of an orthonormal basis of \(L\) gives
\[
 E e^{-g(z+D_m)}\le C\exp\!\left[-c\min\{|z|^2/(m+1),|z|\}\right].
\]
In fact split according as \(\|D_m\|>\|z\|/2\), and use Bernstein's two ranges for the sum of the tilted increments. It follows that uniformly for the indicated \(b\),
\[
 \int_L p_m(z;b)\,dz \le C[(m+1)\log(m+2)]^{q/2}. \tag{6}
\]
For detail, integrate the trivial bound one in a ball of radius \(C_1\sqrt{(m+1)\log(m+2)}\); outside it the Gaussian-plus-exponential tail bound above, times \((m+1)^\kappa\), has bounded integral for \(C_1\) sufficiently large. 

Count first-crossing ancestors whose subtrees hit the target and apply (3) with the subtree hit probability as a weight, which is justified by independence of the fresh descendants. For \(j\le n/2\), use \(e^{V_j}\le e^{h_j}\le C e^{-A}\), (5) and the hit probability \(\le1\). Summing over these \(j\) costs \(C(1+A)e^{-A}\). For \(j>n/2\), condition on the full longitudinal path up to \(j\). When at least \(c j\) lengths are in \([1,2]\), use its lateral density and (6) in addition to (5). The sum is then at most
\[
 C(1+A)e^{-A}\sum_{m\ge0}(m+1)^{-3/2}[\log(m+2)]^{q/2},
\]
because \(j^{-(3+q)/2}(n+1)^\kappa\le C\). Bad length paths cost at most \(e^{-A}(n+1)^\kappa\sum_{j>n/2}O(e^{-c j})\). The finitely many \(n\) where a late piece is too short for the conditional density estimate are covered by using probability at most one and increasing the constant. Thus for every \(n\ge1\),
\[
 P(M_n\le\kappa\log(n+1)-A)\le C(1+A)e^{-A}. \tag{7}
\]

## 4. Lower probability of an appropriately centered hit

Set \(y=\kappa\log(n+1)\), \(a=y/n\), and count by \(Z_n\) the generation-\(n\) particles whose path obeys \(V_j\ge aj\), terminal \(V_n\in[y,y+1]\), and \(\|D_n\|\le1\). For large \(n\), the two-sided density of the tilted endpoint \((V_n,D_n)\) on this fixed-volume window is of order \(n^{-d/2}\): the original \(d\) coordinate sums are independent \(\mathrm{Gamma}(n,1)\) at arguments \(n+O(\log n)\), and the linear transformation to these variables has constant nonzero Jacobian. Among the \(n\) cyclic rotations of any increment list with pairwise distinct centered partial sums \(V_j-jV_n/n\) for \(0\le j<n\), exactly one has all these centered partial sums nonnegative, namely the one starting at the minimum. Distinctness holds almost surely by the continuous joint increment law. The endpoints and the spine weight are rotation invariant, and \(V_n/n\ge a\) in the window. Thus (3) gives \(E Z_n\ge c e^y(n+1)^{-\kappa}=c>0\).

Here is the uniform second moment. To center relative to the line of slope \(a\), tilt the gamma length rate to \(r=d/(d+a)\); then \(J_i-d-a\) is a fixed rescaling of the centered rate-one gamma walk. Between initial and final heights \(b,b'\) above the line over \(m\) steps, the original spine likelihood relative to this tilted law is
\[
 \exp\{m[d\log(1+a/d)-a]+(1-r)(b-b')\}
 \ \le \ e^{\rho(b-b')},\qquad \rho=1-r.
\]
For large \(n\), \(r\) is close to one and \(\rho<1/2\). Let \(Q_m(b,z)\) denote the original spine probability to stay over the remaining line, start at excess \(b\) and lateral \(z\), and end above it at excess in \([0,1]\) with lateral norm at most one. From (4) and the conditional density bound of §2 (bad lengths are exponentially unlikely),
\[
 \sup_z Q_m(b,z)\le C e^{\rho b}(1+b)(m+1)^{-\kappa},\quad
 \int_L Q_m(b,z)\,dz\le C e^{\rho b}(1+b)(m+1)^{-3/2}. \tag{8}
\]
For the integral, integrate the translate of the terminal unit ball for each fixed lateral increment sum and use (4); no density is needed. These bounds hold also for short \(m\) by enlarging constants. The first inequality at the root also gives \(E Z_n\le C e^y(n+1)^{-\kappa}\).

Two distinct successful particles have a last common ancestor at some \(j<n\). Conditional on that ancestor, summing over distinct Poisson children gives exactly the product of the two descendant first-moment kernels by the Poisson factorial moment formula and independent child subtrees. At shared state \((v,z)\), one such mean is at most \(e^{y+1-v} Q_{n-j}(v-aj,z)\), by (3). Hence the expectation of ordered pairs with that split is at most
\[
 C e^{2y} E[e^{-V_j}\mathbf1_{\{V_i\ge ai,\ i\le j\}}Q_{n-j}(V_j-aj,D_j)^2]. \tag{9}
\]
For \(j\le n/2\), use \(\sup Q_m\) twice, \(m=n-j\). Sum over unit intervals for the ancestor's excess \(b=V_j-aj\ge0\); (4), its likelihood factor \(e^{-\rho b}\), and \(e^{-V_j}=e^{-aj-b}\) pay an integrable polynomial of \(b+1\) times \(e^{-(1-\rho)b}\). This gives
\[
 (9)\le C e^{2y-aj}(j+1)^{-3/2}(m+1)^{-2\kappa}.
\]
Sum over \(j\le n/2\) to get \(C e^{2y}(n+1)^{-2\kappa}\). The generation-zero ancestor is deterministic and satisfies the same estimate.

For \(j>n/2\) additionally exploit the shared lateral density conditional on the ancestor's longitudinal path, when the lengths are typical. Use \(\int Q_m^2\le(\sup Q_m)\int Q_m\) and both bounds in (8). This gives
\[
 (9)\le C e^{2y-aj}(j+1)^{-\kappa}(m+1)^{-\kappa-3/2}. \tag{10}
\]
The atypical lengths satisfy the same upper bound: use the squared supremum, the exponentially small tilted ancestor length probability, and the uniform bound on \((b+1)^2 e^{-(1-\rho)b}\), including the same likelihood factors. Then \(2\kappa\ge\kappa+3/2\) and the exponential in \(j\) absorbs \((j+1)^{-\kappa}\). Summing (10) costs \(C e^y(n+1)^{-\kappa}\), because
\[
 \sum_{m=1}^{\lfloor n/2\rfloor} e^{am}(m+1)^{-\kappa-3/2}=O(1).
\]
For \(m\le n/\log(n+1)\) the exponential is bounded. Beyond that cutoff it is at most \((n+1)^{\kappa/2}\), while the unweighted series tail is \(O((\log(n+1)/n)^{\kappa+1/2})\). The exponent \(-\kappa-3/2\) in (10) uses one child's density, rather than dropping both lateral restrictions; the extra decay is needed for this uniform argument in higher dimension. Including the diagonal term \(E Z_n\) proves \(E Z_n^2\le C\).

Paley–Zygmund gives a uniform positive probability, for all sufficiently large \(n\), of \(M_n\le\kappa\log(n+1)+C_0\). To make this probability arbitrarily close to one at a larger bounded shift, use all first-generation children with scaled displacement in \([0,R]^d\). They form a Poisson count of mean \(e^{-d}R^d\), with independent descendant trees. Each tree has a uniformly positive probability of the same bound at depth \(n-1\); adding the child changes the corner cost by at most \(dR\) in the upper direction. Thus
\[
 P(M_n>\kappa\log(n+1)+C_0+dR)\le \exp(-c R^d)
\]
for all large \(n\), uniformly in \(R\ge0\). Together with (7) this proves tightness. Those tail bounds also give \(M_n/n\to0\) a.s. by Borel–Cantelli. Finally invert (2), using \(n=et-(\kappa/d)\log t+O(1)\) as the center, to obtain (1) and the almost sure speed.

## 5. Related results and exact scope

The one-dimensional model and traveling-wave heuristics are due to [Itoh and Krapivsky, J. Phys. A 45 (2012)](https://doi.org/10.1088/1751-8113/45/45/455002). Foss–Konstantopoulos specifically ask about the two-dimensional rectangle and its fluctuations, with separate independent offspring PPPs at reached points; this is not the usual longest increasing subsequence of a single shared planar Poisson cloud. The natural countable exploration is essential to the model interpretation. For related multidimensional branching walks see [Blanchet–Cai–Mohanty–Zhang, arXiv:2404.09064](https://arxiv.org/abs/2404.09064), and [Blanchet–Zhang, arXiv:2410.02635](https://arxiv.org/abs/2410.02635), which obtain directional fixed-ball first-passage expansions/tightness for a Galton–Watson tree with finite offspring second moment and iid jumps under their stated assumptions. Those theorems do not apply to this infinite-mean offspring process or to the rectangle-corner/maximum-generation target. The lateral first-crossing estimate above directly handles both features. A targeted search for the exact 2018 question and the continuum cascade in dimensions at least two, and both public repository indexes, did not locate a matching result; this does not claim exhaustive priority.
