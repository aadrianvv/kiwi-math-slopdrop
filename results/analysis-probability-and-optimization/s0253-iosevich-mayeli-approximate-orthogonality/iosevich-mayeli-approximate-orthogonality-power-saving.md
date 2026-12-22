# Approximate orthogonality has a power-saving bound on curved convex domains

Research note, 19 December 2026. This answers the power-saving question in [Iosevich–Mayeli, arXiv:2301.09144, Remark 1.4, pp. 3–4](https://arxiv.org/pdf/2301.09144#page=4), posed in January 2023; [published chapter, Birkhäuser 2026, pp. 219–233](https://doi.org/10.1007/978-3-031-95551-8_11). The arXiv Remark asks whether a subset \(A'\) of an exponential frame for \(L^2(K)\) satisfying (1.3)–(1.4), with \(c_j\to0\), has \(\limsup_{R\to\infty}\#(A'\cap B_R)/R^{d-\alpha}=0\) for some \(\alpha>0\). Theorem 1.2 gives zero upper density; Remark 1.4 refers to a purported stronger pointwise classification in Theorem 1.7. See the separate companion for why that latter classification does not hold as stated. The present proof does not use it, nor the pinned distance theorem. It gives the power saving even for the nonvanishing error threshold in (B) below. No optimal-exponent claim is made.

**Theorem.** Let \(d\ge2\), and let \(K\subset\mathbb R^d\) be an origin-symmetric convex body with smooth boundary of everywhere positive Gaussian curvature. Use \(\widehat f(\xi)=\int f(x)e^{-2\pi i x\cdot\xi}\,dx\), and put \(h(x)=\sup_{y\in K}x\cdot y\), the Minkowski functional of \(K^\circ\). Let \(A'\subset\mathbb R^d\) have uniformly bounded cardinality in every unit ball. Either one of the following hypotheses suffices for
\[
 \sup_{z\in\mathbb R^d}\#(A'\cap B(z,R))=O(R^{(d+1)/2})\qquad (R\ge1).
\]
(A) The paper's (1.3)–(1.4) hold for \(A'\), with \(1\le p\le\infty\), nonincreasing \(\phi\), and \(c_j\to0\).
(B) There are \(\epsilon_K>0\) sufficiently small depending only on \(K\), and \(T<\infty\), such that
\[
 |\widehat{1_K}(a-b)|\le \epsilon_K |a-b|^{-(d+1)/2}\quad(a,b\in A',\ |a-b|\ge T).
\]
In particular, the question has an affirmative answer for every \(0<\alpha<(d-1)/2\), uniformly in the center of the ball. Only the upper frame bound is used to get bounded local cardinality: test it at \(1_K(x)e^{2\pi i z\cdot x}\), so frequencies near \(z\) each contribute an absolute coefficient at least \(|K|/2\) by continuity at zero. Cover a unit ball by finitely many translates of this small ball. No separatedness convention beyond this is required.

## 1. Positive correlation from the two stationary support points

Write \(s_d=(d+1)/2\) and \(\theta_d=\pi(d-1)/4\). By (1.3), for \(t\in[2^j,2^{j+1})\), the normalized \(L^p\) mean of \(\phi\) over \([2^{j-1},2^j]\) is at least \(\phi(t)\), including the essential supremum convention for \(p=\infty\). Consequently \(t^{s_d}\phi(t)\le 4^{s_d}c_{j-1}\to0\). Since \(h(t)\asymp_K |t|\), (1.4) implies (B).

The standard uniform stationary phase expansion for the two opposite supporting points, e.g. [Iosevich–Mayeli, Lemma 3.1, p. 7](https://arxiv.org/pdf/2301.09144#page=7), is
\[
 \widehat{1_K}(x)=|x|^{-s_d}b(x/|x|)\sin(2\pi h(x)-\theta_d)+O_K(|x|^{-s_d-1}),
\]
where \(b\) is real and strictly positive on the sphere and bounded away from zero. Symmetry gives equal amplitudes at the two points and opposite support levels, producing this single sine; neither parity nor a fixed sign of the sine is needed. By shrinking \(\epsilon_K\) and increasing \(T\), the absolute sine is at most \(1/4\) on every \(a-b\) of length at least \(T\). Thus
\[
 \operatorname{Re}\exp(i(4\pi h(a-b)-2\theta_d))\ge 7/8.
\]
Since \(h\) is Lipschitz, choose a fixed \(\delta>0\) small enough that this real part is at least \(1/2\) also on \(x-y\) for \(x\in B(a,\delta)\), \(y\in B(b,\delta)\) with \(|a-b|\ge T\).

## 2. A uniformly bounded oscillatory multiplier and the cardinality estimate

Let \(\psi\in C^\infty_c([0,\infty))\) be real, \(0\le\psi\le1\), identically one on \([0,2\sup_{|u|=1}h(u)(1+\delta)]\). For \(R\ge1\) set
\[
 L_R(x)=\psi(h(x)/R)\exp(i(4\pi h(x)-2\theta_d)).
\]
We claim \(\|\widehat L_R\|_\infty\ll_K R^{s_d}\). In polar coordinates \(x=r\omega\) for \(r=h(x)\) and \(\omega\in S=\partial K^\circ\), Euclidean volume is \(r^{d-1}dr\,d\sigma_h(\omega)\) with \(d\sigma_h=(\omega\cdot n(\omega))\,d\sigma(\omega)\): the factor comes from the radial column of the surface Jacobian. The polar hypersurface is smooth and of positive Gaussian curvature, because its radial inverse correspondence to the positively curved Gauss parametrization of \(\partial K\) has nonsingular differential; equivalently the positive Hessian of the support function on transverse directions gives a positive second fundamental form for \(h=1\). Its smooth weighted surface measure obeys the standard stationary phase bound
\[
 |\widehat{\sigma_h}(\eta)|\ll_K (1+|\eta|)^{-(d-1)/2}.
\]
It follows from the uniform nondegenerate stationary points of \(\omega\mapsto\omega\cdot\eta/|\eta|\) and integration by parts off their neighborhoods.

If \(|\xi|\ge c>0\), use this decay at \(\eta=r\xi\) in the \(r\)-integral defining \(\widehat L_R(\xi)\). Taking absolute values in \(r\) gives
\[
 |\widehat L_R(\xi)|\ll_{K,c}\int_0^{O_K(R)}r^{d-1}(1+r)^{-(d-1)/2}\,dr\ll_{K,c}R^{s_d}.
\]
In particular no nondegeneracy in the radial variable is assumed at or near resonant \(\xi\). If \(|\xi|<c\), take \(c\) small enough that \(|\xi\cdot\omega|\le1\) on \(S\). Before integrating over \(\omega\), the \(r\)-phase is \(2\pi r(2-\xi\cdot\omega)\). Its derivative is bounded away from zero; integrate \(d\) times on \([0,\infty)\) against \(r^{d-1}\psi(r/R)\). The only possible zero-end boundary term is the bounded \((d-1)\)st derivative there, and the \(L^1(dr)\) norm of the \(d\)th derivative is \(O_K(1)\) by scaling. This gives \(O_K(1)\) uniformly and proves the claim at all dual frequencies.

Let \(A_R=A'\cap B(z,R)\), \(M=\#A_R\), \(v_\delta=|B(0,\delta)|\), and \(f=\sum_{a\in A_R}1_{B(a,\delta)}\). If the balls overlap, the local counting bound still ensures \(\|f\|_2^2\le C_{A',\delta}M v_\delta\). For \(a,b\in A_R\) every difference of the thickened balls has cutoff one. At most \(O_{A',T}(M)\) ordered pairs have \(|a-b|<T\). All others have a real kernel value at least \(1/2\), whereas the bounded short-distance terms each contribute at worst \(-v_\delta^2\). Hence
\[
  \tfrac12 v_\delta^2 M^2-O_{A',T}(v_\delta^2 M)
  \ \le\ \operatorname{Re}\langle L_R*f,f\rangle
  \ \le\ \|\widehat L_R\|_\infty\|f\|_2^2
  \ \ll\ R^{s_d}M .
\]
This yields the theorem. All constants are independent of \(z,R\). The proof controls uniformly small pairwise decay (including the original monotone radial-envelope assumptions); it does not assert a power bound under the different point-cloud-normalized average condition in the paper's Theorem 2.1, nor for arbitrary nonsmooth \(K\).

**Priority.** The indicator and smooth hypersurface expansions are classical stationary phase (see [Herz, Ann. of Math. 75 (1962), 81–92](https://doi.org/10.2307/1970421) and the paper's Lemma 3.1). Prior exact-orthogonality bounds do not address the fixed-small relative error in (B). Iosevich–Mayeli's earlier [On complete and incomplete exponential systems](https://arxiv.org/abs/2007.07972) is credited in their 2023 paper for the no-frame/zero-density conclusion in the ball, not the bound above. A focused search found no earlier proof of the bound under the approximate assumptions.