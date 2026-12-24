# A single stationary orbit can realize an ergodic weak limit by forward recentering

Research manuscript, 18 December 2026. This is a shifted-clock answer to the two-process question in [Thorisson, *Open problems in renewal, coupling and Palm theory* (2011), Problem 3.3, author preprint p.4](https://cms.dm.uba.ar/depto/public/Some%20Open%20Problems-preprint.pdf#page=4), [journal DOI](https://doi.org/10.1007/s11134-011-9241-2). The original synchronized-clock proposal is false even for a fair iid limit, as shown by [the October 2026 de Bruijn-block counterexample](https://we-solve.github.io/contributions/two-process-coupling-characterization-of-weak-convergence/attempt-1/r1/). We do not assert synchronized clocks, nor almost-sure convergence of the path error. Instead there is one fixed target trajectory, each of whose selected recenterings has the full stationary law exactly.

Let \(E\) be Polish, \(\Omega=E^{\mathbb N_0}\), \(S\) be the left shift, and \(\rho\le1\) a bounded compatible product metric. Let \(X\) have an arbitrary law on \(\Omega\).

**Theorem.** If \(\pi\) is stationary and ergodic, then \(S^nX\Rightarrow\pi\) if and only if there exist a single \(Y\sim\pi\), independent of \(X\), and finite random forward integer times \(K_n\ge0\) such that
\[
         S^{K_n}Y\sim\pi\quad\text{for every }n,\qquad
         \rho(S^nX,S^{K_n}Y)\longrightarrow0\quad\text{in probability}.                 \tag{1}
\]
One may additionally require that \(K_n\) are eventually strictly increasing almost surely. Auxiliary uniforms may be used to choose the times, but the same two trajectories are used throughout. For nonergodic \(\pi\), (1) with some joint law of \(X,Y\), not necessarily independent, holds exactly when the following component condition holds. Let \(\kappa_\pi\) be the distribution of the ergodic component under \(\pi\). There must be an ergodic stationary probability \(C\) drawn with law \(\kappa_\pi\) jointly with \(X\) so that
\[
     \mathbb E\,d_{\rm BL}\!\left(\mathcal L(S^nX\mid C),\,C\right)\longrightarrow0,    \tag{2}
\]
where \(d_{\rm BL}\) uses the tests with Lipschitz constant and sup norm at most \(1\) for \(\rho\). This extra condition need not follow from ordinary weak convergence.

## 1. Sampling a tilt from the future of one stationary path

If \(Y\sim\pi_0\) for an ergodic stationary path law \(\pi_0\) and \(h\ge0\) is Borel with \(\mathbb E h(Y)=1\), there is a finite random \(K\ge0\), chosen from \(Y\) and one independent uniform, such that \(S^KY\) has law \(h\pi_0\). We give the elementary one-sided kernel because it can be used measurably for many different tilts. The general connection between balanced transports and orbit recentering and existence of balanced transports without this directional restriction are classical; see [Last–Thorisson (2009), Theorems 4.1 and 5.1](https://arxiv.org/pdf/0906.2062#page=12), and [Holroyd–Peres (2003)](https://arxiv.org/abs/math/0306402) for the extra-head special setting.

In a two-sided stationary extension \(\widehat Y\), put supply \(1\) at every integer \(i\) and demand \(h(Y^{[i]})\) at \(i\), where \(Y^{[i]}=(\widehat Y_{i+j})_{j\ge0}\). In order \(k=0,1,\ldots\), allocate simultaneously, for all \(i\), the minimum of the residual supply at \(i\) and the residual demand at \(i+k\). These pairs are disjoint as edges between the supply and demand copies of \(\mathbb Z\) at one displacement. Thus residuals are nonnegative, decreasing, and translation equivariant. Explicitly the amount \(f_k(y)\) sent from 0 to \(k\), as a function of the single one-sided future, is given by
\[
 f_k(y)=\min\left(
   1-\sum_{\ell<k}f_\ell(y),\
   h(S^k y)-\sum_{\ell<k}f_\ell(S^{k-\ell}y)
 \right).                                                                      \tag{3}
\]
In particular it does not need the negative coordinates of the extension. A finite a.s. tilt can be chosen finite everywhere by modifying its infinite-value null set.

Expected residual supply and demand at the origin are equal after each stage and at infinity by stationarity, equal initial intensities, and dominated convergence. If the common final expectation were positive, the ergodic theorem in the two-sided extension would give a positive density of final unmatched supplies and a positive density of final unmet demands in the positive direction. There would be a positive residual supply at some \(i\) and positive residual demand at a \(j\ge i\). The stage \(k=j-i\) must have exhausted at least one of those two residuals, a contradiction. Both final residuals are therefore zero at every integer almost surely. Selecting \(K\) according to point probabilities \(f_k(Y)\) gives, for any nonnegative Borel \(g\) on \(\Omega\),
\[
 \mathbb E g(S^K Y)
   =\sum_{k\ge0}\mathbb E f_k(Y)g(S^kY)
   =\mathbb E\!\left[g(Y)\sum_{k\ge0}f_k(Y^{[-k]})\right]
   =\mathbb E[g(Y)h(Y)].
\]
This proves the shift claim; the actual implementation (3) uses only the original one-sided path. It is jointly measurable in all parameters of a jointly measurable family of tilts.

## 2. One orbit and many partitions

Suppose first that (2) holds; in the ergodic case \(C=\pi\) is constant and weak convergence is precisely (2). Draw a single \(Y\) conditionally independently of \(X\) given \(C\) with law \(C\). Its unconditional law is \(\pi\). For each \(m\ge1\) choose a finite Borel partition \(\mathcal P_m=(B_0,\ldots,B_r)\) of \(\Omega\), with every cell a \(\pi\)-continuity set, every \(B_i\) for \(i>0\) of diameter at most \(1/m\), and \(\pi(B_0)\le1/m\). To construct it, cover a compact set of mass at least \(1-1/m\) by finitely many balls of radii \(<1/(2m)\) with \(\pi\)-null boundaries, and disjointify the cover and its complement.

For every fixed \(m\), the expected total variation distance between the distributions of the \(\mathcal P_m\)-labels under \(\mathcal L(S^nX\mid C)\) and \(C\) tends to zero. For one cell \(B\) this follows by approximating its indicator from below and above by bounded Lipschitz distance cutoffs at width \(\eta\) from \(B^c\) and \(B\), respectively. The expected approximation gap under \(C\) is the gap under \(\pi\), tending to zero by the continuity-set property. The expected integral differences of the two fixed cutoffs tend to zero by (2). Sum over the finite cells. Choose \(m=m(n)\to\infty\) sufficiently slowly that the expected label TV still tends to zero.

Write \(L_n\) for the cell label of \(S^nX\). Using a finite maximal coupling **conditional on \(C\)**, draw a label \(W_n\) given \(L_n,C\) with conditional law \(C(\mathcal P_{m(n)})\), with \(\mathbb P(L_n\ne W_n)\to0\). This is a measurable kernel: allocate the common minimum at each matched label and couple the remaining disjoint marginal masses by their normalized product. The auxiliary uniforms for these label draws are independent of \(Y\) given \((X,C)\); hence \(Y\) is conditionally independent of \(W_n\) given \(C\).

Given \(C\) and \(W_n=w\), apply (3) with the tilt \(h(y)=\mathbf1_{B_w}(y)/C(B_w)\), using a fresh uniform. Zero denominators occur only on a null event for the chosen label (use \(h=1\) there). We may apply the same kernel to the deterministic recentering \(S^{b_n}Y\), for any fixed \(b_n\ge0\), and set \(K_n=b_n+K'_n\). In either case
\[
   \mathcal L(S^{K_n}Y\mid C,W_n=w)=C(\,\cdot\mid B_w),\qquad
   \mathcal L(S^{K_n}Y\mid C)=C.
\]
Thus the full stationary path law is exact, not just its finite window. A matching nonexceptional label gives path distance at most \(1/m(n)\), and \(\mathbb P(W_n=0)=\pi(B_0)\le1/m(n)\). This proves (1). For the optional ordered clock choose \(b_0=0\) and successively deterministic \(b_{n+1}>b_n\) so large that \(\mathbb P(K_n\ge b_{n+1})\le2^{-n}\), using the already specified finite marginal clock at stage \(n\). The next clock always satisfies \(K_{n+1}\ge b_{n+1}\), and Borel–Cantelli gives the asserted eventual ordering without changing any marginal law.

## 3. Necessity and the nonergodic obstruction

Conversely, convergence in probability in (1) and boundedness of \(\rho\) give \(\mathbb E\rho(S^nX,S^{K_n}Y)\to0\), so weak convergence to \(\pi\) follows in every case. Let \(C\) be the ergodic component of \(Y\): for instance, it is its empirical weak-limit law, determined almost surely by Birkhoff's theorem on a countable convergence-determining family. This observable is unchanged by every finite forward shift, so the exact marginal law \(S^{K_n}Y\sim\pi\) implies \(\mathcal L(S^{K_n}Y\mid C)=C\) even though the times depend on both paths. Conditional coupling bounds \(d_{\rm BL}(\mathcal L(S^nX\mid C),C)\) by \(\mathbb E[\rho(S^nX,S^{K_n}Y)\mid C]\), proving (2).

For a simple failure of (2), let \(X_0\) be a fair bit and at each time \(j\ge0\) flip independently with probability \(1/(2(j+2))\) to get \(X_{j+1}\). Every \(X_n\) is fair and the chance of any flip in a fixed window starting at \(n\) tends to zero. Hence \(S^nX\) converges weakly to the half-and-half mixture of the two constant sequences. Every recentering of a single \(Y\) with that law would have the same fixed random bit \(D=Y_0\) for its first symbol. If (1) held, both \(\mathbb P(X_n\ne D)\) and \(\mathbb P(X_{2n}\ne D)\) would go to zero. Instead
\[
 \mathbb P(X_n\ne X_{2n})=
 \frac{1-\prod_{j=n}^{2n-1}(1-1/(j+2))}{2}
 =\frac{1-(n+1)/(2n+1)}2\longrightarrow\frac14.
\]
Thus the two-process recentering characterization for an ergodic limit cannot transfer verbatim to arbitrary stationary limits.

We found no previous statement of this single-trajectory, exact-marginal recentering characterization; the partition couplings and invariant transport ingredients are classical. This does not rescue the synchronized-clock conjecture, nor claim a characterization by recentering for all nonergodic targets without component compatibility.
