# The optimized inradius and its center in a Gaussian random polytope

Let \(K_n\) be the convex hull of \(n\) independent standard Gaussian points in fixed dimension \(d\ge2\) (or of a Gaussian Poisson process with mean count \(n\)). Write \(R_n\) for the largest radius of a Euclidean ball contained in \(K_n\), \(c_n\) for any measurable choice of its center, and \(R_n^0=\min_{u\in\mathbb S^{d-1}} h_{K_n}(u)\) for the origin-centered radius on the event \(0\in K_n\). The latter event has probability tending to one. Any arbitrary convention for an empty Poisson sample is immaterial.

Put \(m=d-1\), let \(\sigma\) be the uniform probability measure on \(\mathbb S^{m}\), and define
\[
 b_m=\frac{(2\pi)^{m/2}}{|\mathbb S^m|},\qquad
 \alpha_m=\frac{\pi^{(m-1)/2}\Gamma((m+1)/2)}{m!},\qquad
 L_n=\log\frac{(2\log n)^{m/2}}{b_m},\qquad
 a_n=L_n+m\log L_n+\log\alpha_m.
\]
Let \(t_n>0\) solve \(n\bar\Phi(t_n)=a_n\) and put \(\beta_n=n\phi(t_n)\), where \(\bar\Phi,\phi\) are the standard normal tail and density. In particular \(\beta_n\sim a_n\sqrt{2\log n}\).

Let \(\Pi\) be a Poisson point process on \(\mathbb S^{d-1}\times\mathbb R\) of intensity \(d\sigma(u)e^{-z}\,dz\), and define the random convex function \(F(w)=\sup_{(u,z)\in\Pi}(z+w\cdot u)\). It is almost surely coercive and has a unique minimizer \(W\). Put \(S=F(W)\) and \(G=F(0)\). Then
\[
 \bigl(\beta_n(t_n-R_n),\ \beta_n c_n,\ \beta_n(t_n-R_n^0)\bigr)
 \ \xrightarrow{\ d\ }\ (S,W,G). \tag{1}
\]
Here \(G\) is standard Gumbel, whereas \(S<G\) almost surely. Thus changing the center produces a nonvanishing improvement on exactly the fluctuation scale of the centered inradius.

There is an explicit joint density. For \(u=(u_0,\dots,u_d)\) write \(\Delta(u)\) for the \(d\)-volume of their simplex, and put \(\mathcal A=\{u:0\in\operatorname{int}\operatorname{conv}(u_0,\dots,u_d)\}\) and \(M(w)=\int e^{w\cdot v}\,d\sigma(v)\). Then
\[
 f_{S,W}(s,w)=\frac{\exp(-(d+1)s-e^{-s}M(w))}{d+1}
 \int_{\mathcal A} \Delta(u)\exp\Big(w\cdot\sum_{i=0}^d u_i\Big)\prod_{i=0}^d d\sigma(u_i). \tag{2}
\]
Consequently \(e^{-S}M(W)\) has the \(\operatorname{Gamma}(d+1,1)\) law and is independent of \(W\).

**Scope and priority.** [Davydov (2010), Theorem 1](https://arxiv.org/abs/1004.4908) gives the much more general first-order almost-sure Hausdorff limit, implying \(R_n,R_n^0\sim\sqrt{2\log n}\) here. The centered Gumbel follows by a Gaussian cap reduction to [Janson (1986), Theorem 1.2, p. 85, and (9.24), p. 116](https://archive.ymsc.tsinghua.edu.cn/pacm_download/117/6382-11511_2006_Article_BF02399201.pdf#page=3); this scalar consequence is not the main new claim. The additional results are the macroscopic angular localization of the most deficient support directions and the freely optimized law, including its center and (2). The arguments concern fixed \(d\) and the law of the support minimum, not the outer radius or high-dimensional random Gaussian polytopes. We found no prior giving (1) with a free center.

## 1. Scalar coverage and exact calibration

First work with the Gaussian Poisson process. At support level \(t>0\), the points of radius \(r>t\) generate open spherical caps of radius \(\arccos(t/r)=\arctan(\sqrt{r^2-t^2}/t)\) with independent uniform centers. Their count is Poisson of mean \(\Lambda=n\bar F_{\chi_d}(t)\). Conditional on being active, the mark
\[
 s=\log\frac{\bar F_{\chi_d}(t)}{\bar F_{\chi_d}(r)}
\]
is rate-one exponential; it is independent of the direction. At each bounded real \(x\), let \(t=t_n(x)\) solve \(n\bar\Phi(t)=a_n+x\). Mills asymptotics give, uniformly for bounded \(x\),
\[
 \frac{t}{\sqrt{2\log n}}=1+O\!\left(\frac{\log\log n}{\log n}\right),\quad
 t=t_n-\frac{x+o(1)}{\beta_n},\quad
 \Lambda b_m t^{-m}=(a_n+x)(1+O(t^{-2})).
 \tag{3}
\]
For the last identity, \(\bar F_{\chi_d}(t)=[2^{1-d/2}/\Gamma(d/2)]t^{d-2}e^{-t^2/2}(1+O(t^{-2}))\). The derivative relation in (3) follows from \((n\bar\Phi)'=-n\phi\), with logarithmic density variation \(o(1)\) over intervals of size \(O(1/\beta_n)\).

The chi hazard is \(r+O(r^{-1})\), hence \(s=(r^2-t^2)(1+O(t^{-2}))/2\) upon integration, also as \(s\downarrow0\). For \(0<s\le A\log t\) the exact cap radius is \(\sqrt{2s}/t\,[1+O((1+s)/t^2)]\). Choose fixed \(A>m+2\). The probability of any active mark above \(A\log t\) is bounded by \(\Lambda t^{-A}=o(1)\). Using identical centers and marks, sandwich the open caps by geodesic balls of radii \(a_\pm\sqrt{2s}\), \(a_\pm=t^{-1}(1\pm C\log(t)/t^2)\). The law of \(\sqrt{2s}\) is fixed. Janson's one-fold theorem says that for its independent caps with scale \(a\), the covering count \(N_a\) satisfies
\[
 b_m a^m N_a-\log((b_m a^m)^{-1})
 -m\log\log((b_m a^m)^{-1})-\log\alpha_m
 \ \xrightarrow{\ d\ }\ \mathrm{Gumbel}.
\]
Indeed \(b_m=|B^m|\mathbb E(\sqrt{2s})^m/|\mathbb S^m|\), and his (9.24) yields the displayed \(\alpha_m\) after inserting \(\mathbb E(\sqrt{2s})^j=2^{j/2}\Gamma(1+j/2)\). Poissonizing the number of these independent caps does not affect the limit: the count \(N\) has \(b_m a_\pm^m(N-\Lambda)=o_{\mathbb P}(1)\) since \(\Lambda=O(t^m\log t)\). Both scales in the sandwich thus have exposure minus Janson's centering equal to \(x+o_{\mathbb P}(1)\), by (3). The probability of covering the sphere with the actual open caps tends to \(\exp(-e^{-x})\).

For
\[
 Y_n(u)=\beta_n(t_n-h_{K_n}(u)),\qquad E_n(x)=\{u:Y_n(u)\ge x\},
\]
this gives \(\Pr(E_n(x)=\varnothing)\to\exp(-e^{-x})\), using (3) and squeezing levels \(x\pm\epsilon\) to absorb the nonlinear change of thresholds. Empty hulls can be replaced by \(\{0\}\) in these definitions. Taking large fixed \(x\) and then \(n\to\infty\) in the covering result also gives \(\Pr(0\in K_n)\to1\).

## 2. Regional extremes without a regional covering theorem

For tests at a finite list of fixed levels, with probability tending to one all caps at these levels have radii at most a deterministic \(\epsilon_n\to0\): apply the preceding mark truncation at the lowest support threshold, since all other caps have no larger radii and use a subset of its centers. If compact angular windows are positively separated, at arbitrary fixed levels their hit tests, after discarding all caps bigger than \(\epsilon_n\), depend on disjoint regions of the original direction-mark Poisson process. This makes those tests asymptotically independent. The same holds for any bounded functions of the restricted closed bad sets at such windows.

Fix \(x\) and consider a subsequential limit \(E\) of \(E_n(x)\) in the compact hyperspace of closed subsets of the sphere, including \(\varnothing\) as an isolated point. Rotation invariance and \(\Pr(E=\varnothing)=\exp(-e^{-x})\) follow. For every finite list of nonnegative continuous functions \(g_i\) with disjoint compact supports, the variables \(\sup_{E}g_i\), set to zero on the empty set, are independent: these suprema are continuous for Hausdorff convergence and their approximating variables depend only on the separated windows. It follows that the indicators of hits of any finitely many disjoint open sets are independent. Indeed approximate each open set from inside by supports of continuous functions, for example use the positive sets of \((\operatorname{dist}(u,O^c)-1/j)_+\) and then take \(j\to\infty\).

All open balls of angular radius \(r\) have a common hit probability \(p_r\). There are at least \(c_d r^{-m}\) disjoint such balls for small \(r\), by a maximal packing and spherical volume comparison. The probability of missing them all is at least \(\Pr(E=\varnothing)\), and also equals \((1-p_r)^{\#\text{balls}}\). Thus \(p_r=O_x(r^m)\). In particular \(E\) misses each deterministic surface-null set almost surely, by covering a null set by balls with arbitrarily small sum of \(m\)-th powers of radii. To see finiteness of \(E\), cover the sphere by \(O(r^{-m})\) balls of radius \(r\); the number hit is uniformly bounded in expectation. Along \(r\downarrow0\) its lower limit is at least \(\#E\): each fixed finite subset of \(E\) requires distinct balls once the radius is less than half its minimum spacing. Fatou proves \(\mathbb E\#E<\infty\).

The expectation of its counting measure is \(\lambda\sigma\) by rotation invariance. To identify its law, partition into cells of arbitrarily small diameter with surface-null boundaries, refining also any finitely many test regions of null boundary. The cell hit indicators are independent by using their interiors, all their probabilities tend uniformly to zero, and their sum in each region tends almost surely and in \(L^1\) to the region's count. The latter follows since \(E\) is finite and misses all partition boundaries. The elementary law of rare Bernoulli sums gives independent Poisson counts of means \(\lambda\sigma\) in these regions; in particular \(\lambda=e^{-x}\) by the empty probability. This identifies every subsequential limit and proves that \(E_n(x)\) converges in law to the closed finite set of a uniform Poisson process of intensity \(e^{-x}\sigma\).

Therefore for positively separated compact windows \(A_1,\dots,A_k\) of null boundary and positive area, the regional maxima \(\max_{u\in A_j}Y_n(u)\) jointly converge to independent variables of distribution functions \(\exp[-\sigma(A_j)e^{-x}]\). To see the marginal hitting equivalence in the hyperspace, hitting a closed window is closed and hitting its interior is open; the limit misses the boundary. The joint conclusion uses the separated-window independence at the individually tested levels. Either strict or nonstrict inequalities have the same limits by continuity of each regional distribution. The same marginal holds for a single regular compact window without any separation assumption.

These conclusions also hold for the fixed-count Gaussian sample. Given finitely many tested levels, only points with radii above the smallest associated support threshold \(t\) matter. Their total count changes from Poisson \((np)\) to binomial \((n,p)\) with \(p=\bar F_{\chi_d}(t)\); the total variation bound \(O(np^2)=o(1)\) follows from (3). Conditional on that count the active points have the identical distribution. This comparison need not couple the full hull.

## 3. Convergence of the optimization and uniqueness

Define the 1-Lipschitz convex functions \(F_n(w)=\sup_u(Y_n(u)+w\cdot u)\). On each bounded \(w\)-ball they converge in law, in uniform norm, to \(F\). Here is an explicit approximation. Choose pairwise positively separated compact patches of diameter at most \(\delta\), each with null boundary and with total area arbitrarily near one, by taking a fine regular finite partition and shrinking its cells slightly. Within patch \(A_j\), replace \(w\cdot u\) by \(w\cdot u_j\) for a representative \(u_j\in A_j\). The error on the radius-\(R\) ball is at most \(R\delta\). The resulting maximum of finitely many affine functions converges in uniform norm by the regional law, since the analogous patch maxima of the marks of \(\Pi\) have the same independent Gumbel distributions. The part outside the patches is harmless: choose \(B\) large so that the union of patches of total area at least \(1/2\) has a maximum above \(-B\) with high probability. The closure of the leftover region has arbitrarily small area and null boundary, so its maximum is below \(-B-2R-1\) with high probability, by the one-region limit. Thus it cannot beat the patch values on the radius-\(R\) ball. The same argument applies to \(\Pi\); letting the approximation errors tend to zero proves the claim on each compact. This proof uses only macroscopic regional extrema, not a local shape or marked extremizer process at the cap scale.

For tightness of minimizers use \(2d\) fixed separated patches around the directions \(\pm e_i\), small enough that for every nonzero \(w\) one entire patch has \(w\cdot u\ge c_d|w|\). With probability arbitrarily near one each has a score above \(-B'\) for some sufficiently large fixed \(B'\). Then \(F_n(w)\ge c_d|w|-B'\) for all \(w\). Since \(F_n(0)\) is tight, all its minimizers are tight. The same patch argument gives almost-sure coercivity of \(F\), since each fixed positive-area patch has at least one mark at some finite height almost surely.

On bounded \(w\)-sets \(F\) is the maximum of finitely many affine marks; uniformly very low marks cannot beat any fixed mark there. At a minimizer the convex hull of the slopes of its active marks contains zero, since otherwise a separating direction strictly decreases the maximum locally. Almost surely no at most \(d\) slopes are linearly dependent, no \(d+1\) slopes are affinely dependent, and no \(d+2\) mark hyperplanes \(z_i+w\cdot u_i=s\) meet at a common \((s,w)\); the directions and marks have continuous distributions, and one can first consider finite intensity height windows and then countably exhaust. Thus exactly \(d+1\) slopes are active and zero lies in their simplex interior. In every nonzero displacement direction the maximum of the active slopes has strictly positive increment, so the minimizer is unique.

By the support inequalities for a translated ball, \(F_n(\beta_n c)=\beta_n(t_n-\min_u[h_{K_n}(u)-c\cdot u])\). Its minimum is the first coordinate in (1). Local uniform convergence in distribution, tightness of minimizers and almost-sure uniqueness imply joint convergence of the minimum, any chosen minimizer, and the value at zero. Explicitly one may work on a sufficiently large ball outside which the minimizers have arbitrarily small probability, and apply the deterministic continuity of the minimum and of minimizers at a function with a unique minimizer strictly inside that ball. Finally, the top mark at \(w=0\) is unique and separated in height from the second. Moving a small distance opposite its slope decreases that mark and cannot bring any other one up to its old height. Hence \(S<G\) almost surely.

## 4. Density of the optimum

Use the Poisson factorial formula on ordered candidate \(d+1\)-tuples, dividing by \((d+1)!\). For slopes in \(\mathcal A\), solve \(z_i=s-w\cdot u_i\); the absolute Jacobian from \((s,w)\) to the heights is \(d!\Delta(u)\). Such a tuple gives the optimizer exactly when no other mark satisfies \(z+w\cdot v>s\). Those forbidden marks have intensity \(e^{-s}M(w)\), and the inserted tuple contributes density \(\prod_i e^{-z_i}\). Conversely the unique minimizer has exactly its one unordered active tuple, by §3. These observations give (2). In the change of variable \(b=e^{-s}M(w)\), the \(s\)-dependent factor of (2) against \(|ds|\) becomes \(M(w)^{-(d+1)}b^d e^{-b}\,db\), which factors the joint density into the stated gamma law and the law of \(W\).
