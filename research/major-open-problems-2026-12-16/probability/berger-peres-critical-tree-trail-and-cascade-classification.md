# The critical tree-trail criterion and arbitrary-reference cascade decomposition

Research manuscript, not externally refereed.

**Scope and priority.** [Berger–Peres, *Detecting the trail of a random walker in a random scenery*, EJP 2013, Theorems 1.7–1.8](https://arxiv.org/pdf/1210.0314#page=3) distinguish tree trails whose local cylinder dimension is strictly below or above the relative entropy; their theorems do not treat equality. The same likelihood is a Mandelbrot cascade on an arbitrary initial measure. [Barral–Jin, IMRN 2022, Theorem 2.1 and §§2.2–2.2.2](https://arxiv.org/pdf/2006.12082#page=4) already give the two spine bounds used below: sum finite implies preservation, and unbounded spine term implies loss. They treat the strict dimension regimes, additional ergodic/Gibbs scopes and the earlier Fan capacity criterion in the percolative case. Peyrière's size-biasing and [Waymire–Williams, 1994](https://arxiv.org/abs/math/9410222) supply the classical spine decomposition on uniform and related measures. Neither these methods nor the known strict entropy thresholds are claimed as new. The advance is that for **every** locally finite tree and every ray measure, for iid multipliers with nonconstant size-biased logarithm, the two spine bounds exhaust all possibilities, giving the exact Lebesgue decomposition and retained expected mass. With a \(2+\epsilon\) tilted-log moment the criterion is a deterministic Gaussian series for *arbitrary*, possibly oscillatory ray cylinder scales. No criterion is asserted here for the distinct variance-zero percolation model, or for non-tree trail intersections.

## 1. Exact decomposition

Let \(T\) be a locally finite rooted tree and \(\Psi\) any probability measure on its infinite rays. Write \(x_n\) for the depth-\(n\) vertex of a ray \(x\) and \([x_n]\) for its cylinder. Ignore the \(\Psi\)-null union of zero-mass cylinders. Under \(P\), attach iid finite nonnegative weights \(W_v\) to non-root vertices with \(\mathbb E W=1\). Under \(Q\), first draw \(x\sim\Psi\), then sample weights on the ray independently from the size-biased law \(P_*(dw)=w P(W\in dw)\) and use the original independent law off the ray. Root labels are omitted; in the finite-letter model multiplying by the single positive root likelihood cannot affect the classification. Put
\[
 L_n=\sum_{|v|=n}\Psi([v])\prod_{u\in(o,v]}W_u,\qquad
 b_n(x)=-\log\Psi([x_n]).
 \tag{1}
\]
Thus \(L_n=dQ|_{\mathcal F_n}/dP|_{\mathcal F_n}\) for the observations through depth \(n\), and \(Z=\lim_nL_n\) exists and is finite \(P\)-almost surely. For \(Y_i\) iid with the law of \(\log W\) under \(P_*\), let \(S_n^*=\sum_{i\le n}Y_i\). Assume \(Y_1\) is nonconstant; it is finite almost surely under \(P_*\), even if \(W=0\) is possible under \(P\). Define the Borel set of rays
\[
 G=\left\{x:\Pr_*\!\left(\limsup_n[S_n^*-b_n(x)]<+\infty\right)=1\right\}.
 \tag{2}
\]
The event inside (2) is a tail event of the iid scores, so every ray in the support has one of the two regimes. Borel measurability follows because \(b_n(x)\) is a cylinder function and the indicated event is defined using countable comparisons.

**Theorem.** The absolutely continuous part of \(Q\) with respect to \(P\) is exactly the subprobability obtained by planting with \(x\in G\); the complementary planting law is singular. In particular
\[
 \mathbb E_P Z=\Psi(G),\qquad
 L_n\text{ is uniformly integrable under }P\ \Longleftrightarrow\ \Psi(G)=1,\qquad
 Z=0\text{ a.s. under }P\ \Longleftrightarrow\ \Psi(G)=0.
 \tag{3}
\]
If \(W>0\) almost surely under \(P\), then \(Z>0\) almost surely whenever \(\Psi(G)>0\). Thus in the Berger–Peres model of two fully supported distinct finite letter laws \(\mu,\nu\), where \(W=\nu(\omega)/\mu(\omega)\) and \(P_*\) corresponds to \(\nu\), the nonzero absolutely continuous component is equivalent to \(P\). This need not be true for zero multipliers in the abstract model.

## 2. A logarithmic gap for all deterministic boundaries

The following fact uses **no moment** of the real iid scores. Let \(b_n\) be any deterministic finite real sequence. Then, for any nonconstant finite iid real \(Y_i\), exactly one of
\[
 \limsup_n(S_n^*-b_n)=+\infty\ \text{a.s.},\qquad
 \sum_n \exp(S_n^*-b_n)<\infty\ \text{a.s.}
 \tag{4}
\]
holds. More particularly, the second alternative has \(S_n^*-b_n\le-C\log n+O(1)\) eventually for every fixed \(C>0\), almost surely.

To prove this, choose two bounded Borel sets \(A,B\) of positive score probability, with every point of \(B\) above every point of \(A\) and a positive separation. Move probability \(\delta_j=d/(j+J)\) from \(A\) to \(B\) at step \(j\), proportionally to the original score law within each set. Choose \(J\) large so the densities relative to the original law lie between \(1/2\) and \(3/2\). The squared \(L^2\) density change at step \(j\) is \(\delta_j^2(1/\Pr(A)+1/\Pr(B))\). Both the forward and reverse infinite products of likelihood ratios have \(L^2\)-bounded finite-coordinate martingales, by the summability of these changes and comparison of the reverse second moments by a factor at most two. Hence the product laws are mutually absolutely continuous. Couple them independently over steps by sampling the original score and, only when it is in \(A\), replacing it with an independent sample conditional on \(B\) with probability \(\delta_j/\Pr(A)\). The increase \(D_j\) is bounded and nonnegative, has mean \(\delta_j(\mathbb E[Y\mid B]-\mathbb E[Y\mid A])\) and variance \(O(\delta_j)\). The independent centered series with summands \((D_j-\mathbb E D_j)/\log(j+1)\) converges almost surely since its variance sum is finite. Kronecker's lemma gives
\[
 \frac{\sum_{j\le n}D_j}{\log n}
 \longrightarrow d(\mathbb E[Y\mid B]-\mathbb E[Y\mid A])\quad\text{a.s.}
\]
If the first event in (4) has probability zero, then the tilted scores also have this limsup less than \(+\infty\), by the product equivalence. Taking \(d\) large compared to the prescribed logarithmic constant proves the bound for the original scores. Countably many integer constants suffice. Conversely an unbounded limsup rules out the sum's convergence. The limsup event is unchanged by a finite number of score changes, which only add a finite constant eventually, so it has probability zero or one. This proves (4), including at arbitrary oscillatory boundaries, and shows that adding any \(O(\log n)\) deterministic sequence to the boundary does not change the regime: otherwise apply the summability-side logarithmic margin to the shifted boundary and derive a contradiction for the original one.

## 3. Spine and measure identification

On a joint realization of the planted ray and scenery, let \(V_k=\prod_{j\le k}W_{x_j}\), with \(V_0=1\). A direct split by when a second ray first leaves the planted ray, the same calculation as in Barral–Jin (2.7), gives
\[
 L_n\ge V_n\Psi([x_n]),\qquad
 \mathbb E_Q[L_n\mid x,(W_{x_j})_{j\ge1}]
 = V_n\Psi([x_n])
   +\sum_{k<n}V_k\{\Psi([x_k])-\Psi([x_{k+1}])\}.
 \tag{5}
\]
Every other factor in this conditional expectation has mean one, since a ray in a tree does not rejoin after splitting. The last expression is at most \(\sum_{k\ge0}V_k\Psi([x_k])\), where \(\Psi([x_0])=1\). Under \(Q\), \(L_n>0\) for every \(n\) almost surely and \(1/L_n\) is a nonnegative supermartingale: its conditional expected next value is \(P(L_{n+1}>0\mid\mathcal F_n)/L_n\) on \(\{L_n>0\}\). Thus the limit \(L^Q\in(0,\infty]\) under \(Q\) exists. By (4) and conditional Fatou in (5), \(L^Q<\infty\) almost surely for planted rays in \(G\); on the complement, the first inequality of (5) forces \(L^Q=\infty\). This identifies the finite-likelihood event on the joint law exactly, not only in expectation.

For completeness let \(A_M=\{\sup_nL_n\le M\}\). If \(f\) is bounded and measurable at a finite level, use the likelihood identity with \(f\,\mathbf1_{\{\max_{j\le n}L_j\le M\}}\) and let \(n\to\infty\). Bounded convergence on both sides gives \(E_Q[f\,\mathbf1_{A_M}]=E_P[fZ\,\mathbf1_{A_M}]\). The identity extends to the full observation sigma field by a monotone class argument. Taking \(M\to\infty\), the union of the \(A_M\) has full \(P\)-probability (the \(P\)-limit is finite), and agrees with \(\{L^Q<\infty\}\) under \(Q\). Thus the identified finite part is exactly \(Z\,dP\), and the rest lies on a \(P\)-null set. This yields (3), using the standard identity \(E_PZ=1\) for uniform integrability of a nonnegative mean-one martingale. If all multipliers are positive, changing finitely many of them multiplies all \(L_n\) by bounded positive factors in the sense of two-sided inequalities. Therefore \(\{\liminf L_n>0\}\) is a product-tail event, and when its probability is positive it is one. This proves the equivalence assertion.

## 4. An explicit deterministic Gaussian block test

Assume in addition \(E[W|\log W|^p]<\infty\) for some \(p>2\), with the zero contribution at \(W=0\). Put \(H=E[W\log W]\) and \(\sigma^2=E[W(\log W-H)^2]>0\). For any reference ray define \(a_n=b_n(x)-nH\), and for integer \(j\ge0\) define the finite normal probability
\[
 p_j(x)=\Pr\bigl(\exists n\in[e^j,e^{j+1})\cap\mathbb N:\ \sigma B(n)>a_n\bigr),
 \tag{6}
\]
where \(B\) is standard Brownian motion. The covariance of the vector \((B(n))\) on this finite range is \(\min(n,m)\), so (6) is given by finite Gaussian integration with a deterministic boundary, no planted measure or cascade expectation. Then the set \(G\) in (2) consists exactly of those rays for which \(\sum_j p_j(x)<\infty\).

To verify this series test, let \(X_s=e^{-s/2}B(e^s)\) for \(s\ge0\), the stationary standard-normal Ornstein–Uhlenbeck process with covariance \(e^{-|s-t|/2}\). The events in (6) depend on disjoint consecutive OU time blocks. For the indicators of blocks \(i<j\) (center their means), conditional independence of past and future given the endpoint and the Markov property give absolute covariance at most
\[
 e^{-(j-i-1)/2}\sqrt{p_i p_j}.
\]
Indeed condition the two block indicators on the states at \(i+1\) and \(j\), respectively. Conditional expectation contracts \(L^2\), and the OU transition over the intervening interval has norm \(e^{-(j-i-1)/2}\) on centered \(L^2\) by the Hermite polynomial eigenbasis; the adjacent case is Cauchy–Schwarz. Summing covariances with \(2\sqrt{p_i p_j}\le p_i+p_j\), the variance of the count through any number of blocks is at most a constant times its mean. If the probability sum diverges, use Chebyshev and Borel–Cantelli at a deterministic subsequence on which the mean is at least \(k^2\) to obtain infinitely many crossing blocks almost surely. If it converges, use the first Borel–Cantelli lemma.

Now choose \(2<p_0<\min(p,3)\) and \(1/p_0<\beta<1/2\). The strong approximation for iid variables with a finite \(p_0\)-th moment, [Major, 1976, Corollary to Theorem 1, display (2′), and its \(g(x)=|x|^{p_0-2}\) consequence](https://link.springer.com/content/pdf/10.1007/BF00532673.pdf#page=2), couples \(S_n^*-nH\) and \(\sigma B(n)\) with error \(o(n^{1/p_0})\) almost surely. The laws of the Brownian integer samples shifted by either sign of \(g_n=(1+n)^\beta-1\) are equivalent to their original law: the Gaussian increment mean changes have finite square sum, so the two product likelihoods are \(L^2\)-bounded, as in §2. If the series converges, the Brownian samples are eventually below the boundary even when shifted up by \(g_n\), giving eventual bound \(S_n^*-b_n(x)\le-g_n/2\). If it diverges, the Brownian samples still exceed the boundary infinitely often when shifted down by \(g_n\), forcing \(\limsup(S_n^*-b_n(x))=+\infty\). This proves the exact test.

## 5. Sharp critical examples, and optimality of the uniform ray on spherical trees

Suppose \(T\) is spherically symmetric with \(B_n\) vertices at depth \(n\). The uniform ray has \(b_n=\log B_n\). If it is in the first regime of (4), then every ray measure is singular in the trail problem: for any \(\Psi\), the \(\Psi\)-probability of a depth-\(n\) cylinder mass \(<B_n^{-1}n^{-2}\) is at most \(n^{-2}\). Thus \(b_n(x)\le\log B_n+2\log n\) eventually on \(\Psi\)-almost every ray. The logarithmic margin result in §2 makes the divergent regime unchanged by that deterministic logarithmic addition, and the inequality transfers it to \(\Psi\). Conversely, if the uniform ray is in the second regime it already supplies a fully preserved cascade and, for positive weights, an indistinguishable trail. Hence (6), with \(b_n=\log B_n\) under its moment hypothesis, is also the exact existence test for an indistinguishable ray law on a spherical tree.

In the same moment scope, take any real \(\theta\) and a spherical tree with
\[
 \log B_n=nH+\sigma\sqrt{2n\bigl(\log\log n+\theta\log\log\log n\bigr)}+O(1).
 \tag{7}
\]
Such trees exist: choose an integer \(D\) with \(\log D>H>0\), and use \(D\) children on precisely those generations at which the integer part of the target expression in (7) divided by \(\log D\) increases, and one child otherwise. Eventually successive integer changes are zero or one since the continuous increments tend to \(H\); a finite initial segment can realize the first large chosen count. All these trees have \(\log\operatorname{br}(T)=H\), as is immediate by summing cylinder mass bounds over each level and testing with the uniform ray, and the latter has local dimension exactly \(H\).

The exact answer at (7) is singularity for every ray law when \(\theta\le3/2\), and full preservation for the uniform ray when \(\theta>3/2\). Here is a check of the discretization in the borderline integral test. For a block in (6), the standardized thresholds \(a_n/(\sigma\sqrt n)\) differ by \(O(1/u_j)\) uniformly from \(u_j=\sqrt{2(\log j+\theta\log\log j)}\) as \(j\to\infty\). The crossing probability of the OU process on this block, sampled at the indicated logarithmic integer grid, is of order \(u_j^2(1-\Phi(u_j))\), with constants unaffected by perturbing the level by \(O(1/u_j)\). For the upper bound split a unit OU interval into \(O(u_j^2)\) pieces of length at most \(u_j^{-2}\). At the start of each piece with value \(Z\), the process can be written \(e^{-s/2}(Z+B'(e^s-1))\), with \(Z\) standard normal and \(B'\) independent Brownian. The probability of exceeding a positive level \(u\) by that time is at most \(\Pr(Z+\sqrt{e^{u_j^{-2}}-1}\,|G|>u)\) with independent standard normal \(G\), by reflection. This is at most \(2\overline\Phi(u/\sqrt{1+e^{u_j^{-2}}-1})=O(\overline\Phi(u_j))\) for \(u=u_j+O(1/u_j)\). For the lower bound select \(\asymp u_j^2\) points of the logarithmic integer grid spaced at order \(u_j^{-2}\) (the maximum grid mesh is \(O(e^{-j})\)). At two selected points \(k\) grid spacings apart the correlation satisfies \(1-\rho\ge ck/u_j^2\). Bounding their joint exceedance by the tail of their normalized sum gives \(O(\overline\Phi(u_j)e^{-c'k})\). Thus the count of selected exceedances has second moment at most a constant times its expectation \( \asymp u_j^2\overline\Phi(u_j)\), and a second-moment bound gives the lower estimate. Consequently
\[
 p_j\asymp j^{-1}(\log j)^{1/2-\theta},
\]
whose series converges precisely for \(\theta>3/2\). This provides opposite outcomes at the same branching number and local dimension, with the critical logarithmic scale explicitly identified.
