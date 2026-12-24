# Generic squared Christoffel–Darboux kernels have every weak subsequential limit

**Theorem.** Fix a nondegenerate compact interval \(I\). In \(\mathcal P(I)\), the space of Borel probability measures on \(I\) with its weak topology, there is a comeager class of nonatomic measures \(\mu\) with support exactly \(I\) such that for \(\mu\)-almost every \(x\) and **every** \(\pi\in\mathcal P(I)\), some \(n_j\to\infty\) satisfy
\[
 \frac{p_{n_j}^\mu(x)^2}{K_{n_j}^\mu(x,x)}\longrightarrow1,
 \qquad \frac{|K_{n_j}^\mu(x,y)|^2\,d\mu(y)}{K_{n_j}^\mu(x,x)}
              \ \Longrightarrow\ \pi(dy).
\]
Here \(p_n^\mu\) are the real orthonormal polynomials, \(K_n^\mu(x,y)=\sum_{j=0}^n p_j^\mu(x)p_j^\mu(y)\), and \(\Longrightarrow\) denotes weak convergence on \(I\). Thus the kernel cluster set is the whole probability space, even along subsequences where the last polynomial exhausts the diagonal kernel. In particular the literal weak localization of [Breuer–Last–Simon Conjecture 1.4, 2008 preprint](https://arxiv.org/pdf/0809.2255#page=5) and the displayed ratio prediction of [Van Assche Problem 1.6 from the 2008 open-problem session](https://wis.kuleuven.be/analyse/members/walter/jatopen-problems.pdf#page=7) both fail almost everywhere for a topologically generic measure. A separate [paired-split companion](nevai-condition-cantor-counterexample.md) gives explicit Cantor counterexamples and does not require Baire category. [Finski, §6](https://arxiv.org/html/2508.03416v1#S6) revisits pointwise localization in the broader setting of Bergman kernels. We make no claim for the non-pluripolar class considered in that paper or against its averaged theorem.

Abbreviate the ratio by \(F_n^\mu(x)\), the normalized squared-kernel probability by \(\eta_{n,x}^\mu\), and the distance metrizing weak convergence on this compact interval by \(W_1\). A change of scale reduces the proof to \(I=[0,1]\).

## 1. A group split puts the new direction wherever desired

Take a finite atomic probability \(\nu\) with \(s\) distinct atoms and select \(m+1\) distinct atoms \(x_i\) of masses \(M_i>0\), \(0\le i\le m\). The zeroth is called the primary atom and the others its satellites. Put \(q(y)=\prod_{u\in\operatorname{supp}\nu}(y-u)\). Fix \(\theta\in(0,1)\), positive numbers \(\lambda_i\) with \(\sum_{i=0}^m\lambda_i=1\), and a small parameter \(t>0\). Split the \(i\)-th selected atom into mass \(\theta M_i\) at \(x_i-(1-\theta)h_i\) and \((1-\theta)M_i\) at \(x_i+\theta h_i\), where
\[
 h_i=\frac{t\sqrt{\lambda_i}}{\sqrt{M_i}\,|q'(x_i)|}.
\]
All unselected atoms stay in place. Denote the new measure by \(\nu_t\). The selected offsets preserve every barycenter and go to zero for fixed old configuration and fixed weight parameters.

The moment Gram system for degrees \(<s\) stays invertible down to \(t=0\). Since \(q\) vanishes at the original atoms and the first-order terms at each split cancel, its inner products with monomials of degree \(<s\) are \(O(t^2)\); its correction to the degree-\(s\) monic orthogonal polynomial therefore has all coefficients \(O(t^2)\). As in the paired-split proof, the squared norm of the new monic polynomial is
\[
 t^2\theta(1-\theta)\sum_i\lambda_i+O(t^3)=t^2\theta(1-\theta)+O(t^3).
\]
Its normalized version \(p_s^{\nu_t}\) has, in the limit, squared \(L^2\)-mass \(\lambda_i\) on the two children of \(i\), and zero at unselected atoms. Its squared value at the rare (left) primary child tends to \(\lambda_0(1-\theta)/(M_0\theta)\). By interpolation, the old degree-\((s-1)\) kernel tends at that child to \(1/M_0\) on the diagonal and zero against evaluation at any distinct old atom, including the parent of each satellite child. Thus the ratio limit at the rare primary child is
\[
 f(\theta,\lambda_0)=\frac{\lambda_0(1-\theta)}{\theta+\lambda_0(1-\theta)}.
\tag{1}
\]
At this child the squared-kernel measure puts limiting mass \(\lambda_i f(\theta,\lambda_0)\) on satellite pair \(i\): the old off-diagonal kernel tends to zero there, so the limiting numerator is exactly the new polynomial's squared contribution. The statement also holds for the integral of a continuous function equal to 1 on that satellite's root interval and 0 on all other root intervals. In fact all other atoms assigned to that satellite interval were unchanged, where the limiting old-kernel and new-polynomial contributions both vanish. Such a test equals the satellite-interval indicator on all measures in the fixed finite forest we use below.

## 2. Approximating an arbitrary weak target on almost all primary branches

Fix an arbitrary finite target \(\pi=\sum_{i=1}^m u_i\delta_{z_i}\) with all \(u_i>0\), a tolerance \(\delta>0\), and a seed probability on \(I\). Approximate the seed by a finite atomic probability at distinct interior points; these are the primary roots. For **each** primary root, add \(m\) distinct satellite roots, the \(i\)-th within \(\delta/4\) of \(z_i\). All locations of this finite forest are distinct and interior, possible even for a target at an endpoint or coinciding with a primary center. Allocate to all satellites combined a positive mass \(\tau\) as small as desired (reducing the primary masses by the factor \(1-\tau\)). Prescribe disjoint root intervals, with the \(i\)-th satellite interval wholly within \(\delta/4\) of \(z_i\). Moving at most mass \(\tau\) over the interval changes \(W_1\) by at most \(\tau\) after rescaling.

Grow a binary genealogy at each root. For each primary tree and its \(m\) satellites, split the atoms corresponding to the same binary word simultaneously, processing the finite forest breadth-first. At level \(d\) first fix
\[
 \theta_d=\frac1{d+2},\qquad
 \lambda_0=\sqrt{\theta_d},\qquad
 \lambda_i=(1-\sqrt{\theta_d})u_i\quad(1\le i\le m).
\]
Then take \(t\) sufficiently small for the finite configuration at that split. Equation (1) tends to 1 as \(d\to\infty\), and \(\lambda_i f(\theta_d,\lambda_0)\to u_i\) for each satellite. In this choice of order no continuity estimate uniform in \(d\), node masses, or positions is needed.

At each finite step protect the ratio and all satellite test integrals at the rare primary child to within \(2^{-d}\) of their limits. This is done by the same finite-moment and small-movement mechanism as in the paired proof: after taking \(t\) small enough for errors \(<2^{-d-1}\), positivity of the new Gram system through degree \(s\) provides a tolerance \(\varepsilon>0\) in \(W_1\) and in the evaluation point so that these inequalities persist with errors \(<2^{-d}\). Assign all new children disjoint centered closed intervals inside their parents and of diameter at most \(2^{-d^2}\), the rare primary child additionally within the point tolerance. At subsequent step numbers \(j>j_0\), where \(j_0\) indexes a protected split, bound the greatest motion by \(2^{-(j-j_0+1)}\varepsilon\) for each earlier constraint. A further summable bound makes the total change from the finite seed as small as desired. Each finite stage has finitely many constraints, all achievable because \(h_i\to0\) as \(t\to0\). Coupling each moved atom to its new children proves convergence in \(W_1\) with the promised protections.

The limit \(\mu\) gives each cylinder its prescribed mass as in the paired proof. All roots use child proportions \(\theta_d,1-\theta_d\), so each root's largest depth-\(d\) mass is at most its mass times \(2/(d+2)\); the measure is nonatomic. Each primary tree's paths with finitely many rare children form a countable null set. For every other primary path \(x\), along the rare levels the protected \(F_s^\mu(x)\to1\), and the mass \(b_{i,d}\) of \(\eta_{s,x}^\mu\) in the corresponding satellite root interval tends to \(u_i\). Match mass \(\min(b_{i,d},u_i)\) in that interval to \(z_i\), costing at most \(\delta/4\) times the matched total mass; all unmatched mass can be transported at cost at most \(1-\sum_i\min(b_{i,d},u_i)\) since the ambient diameter is 1. Hence \(W_1(\eta_{s,x}^\mu,\pi)<\delta\) for all sufficiently late rare levels. The primary roots have combined mass \(1-\tau\); no behavior is required on the tiny satellite measure. This proves the density ingredient with an arbitrary fixed tolerance, not with a single fixed Cantor witness for every target.

## 3. Baire argument

Write \(\mathcal X\) for the probabilities on \(I\) with infinite support. It is a dense \(G_\delta\) in \(\mathcal P(I)\) because support size at most \(r\) is a closed condition for every \(r\), and finitely supported measures can be approximated by adding a little Lebesgue measure. For each fixed \(n\), the map
\[
 (\lambda,x)\longmapsto \big(F_n^\lambda(x),\eta_{n,x}^\lambda\big)
\]
on \(\mathcal X\times I\) is jointly continuous. Indeed the degree-\(\le n\) Gram matrix is positive definite and depends continuously on the moments through degree \(2n\); its orthonormal-polynomial coefficients are continuous under that condition. This gives uniform convergence of the squared polynomial kernels for convergent pairs \((\lambda,x)\) as functions of \(y\in I\). The denominator is positive, and integrating against \(\lambda\) and a bounded continuous test proves weak continuity of the kernel probability.

Fix a countable dense family \(\{\pi_l\}_{l\ge1}\) of finitely supported probabilities on \(I\). For \(l,N\ge1,\ k\ge2\), let
\[
 \mathcal U_{l,k,N}=\left\{\lambda\in\mathcal X:
 \lambda\{x:\exists n\ge N,\ F_n^\lambda(x)>1-1/k,\ W_1(\eta_{n,x}^\lambda,\pi_l)<1/k\}>1-1/k\right\}.
\]
The product test set is open by the joint continuity. Since \(\lambda\mapsto\delta_\lambda\otimes\lambda\) is weakly continuous, Portmanteau proves \(\mathcal U_{l,k,N}\) open. For the claimed continuity, along a convergent sequence of \(\lambda\)'s any bounded continuous product test is uniformly continuous on the product of that compact sequence with \(I\); one may replace its first variable with the limit and then use the weak convergence in its second variable. Density of \(\mathcal U_{l,k,N}\) follows from §2 by first fixing \(l,k,N\), then choosing tolerance \(\delta=1/k\), satellite mass \(\tau<1/(2k)\), and arbitrarily small approximation distance. Almost every primary branch qualifies at all sufficiently late rare levels.

Take the intersection over \(l,k,N\). For each \(l,k\), continuity from above in \(N\) shows that the points with arbitrarily late witnesses have measure at least \(1-1/k\). These sets decrease in \(k\), and the lower bounds tend to 1, so their intersection has full measure; then intersect over \(l\). At any such \(x\), every \((1,\pi_l)\) is a subsequential limit of the pair \((F_n^\mu(x),\eta_{n,x}^\mu)\) by choosing increasing indices for increasing \(k\). The set of subsequential limits of this sequence in the compact metric space \([0,1]\times\mathcal P(I)\) is closed, so contains every \((1,\pi)\). This gives the quantifier over **all** \(\pi\) on one \(\mu\)-full set of \(x\).

The residual conclusion in \(\mathcal X\) is residual in the whole space since \(\mathcal X\) is a dense \(G_\delta\). Full support is a dense \(G_\delta\) as well (positive mass in every relative basic interval; add a little Lebesgue measure for density). Any measure with the proved almost-everywhere conclusion is nonatomic: at an atom of mass \(M\), Bessel applied to its indicator gives \(\sum_n p_n^\mu(x)^2\le 1/M\), hence \(F_n^\mu(x)\to0\). No Stahl–Totik regularity follows from full support; indeed a further residual intersection gives liminf of the monic minimal norms to the power \(1/n\) equal to zero. For every \(k,N\) the existence of some monic polynomial of degree \(n\ge N\) whose squared norm is \(<k^{-2n}\) is open (strict testing by one polynomial) and dense (use arbitrarily well approximating finite atomic measures and polynomials vanishing on their atoms). This liminf excludes regularity on an interval of positive capacity.
