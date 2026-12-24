# The exact midpoint radius in finite-codimensional Hardy balls

17 December 2026. Research draft for independent review. This answers the quantitative question in [Dyakonov, *Inner Functions as Strongly Extreme Points: Stability Properties* (2023), Theorem 1.2 and closing remark (2)](https://arxiv.org/pdf/2301.11162#page=8). In the paper the optimal \(\varepsilon^*(N,\eta,\gamma)\) lay between \((c\gamma)^N(1-\eta)\) and \(\sqrt{1-\eta^2}\). The latter is exactly the answer for all parameter values, since the individual approximate-midpoint radius is explicitly determined. The same individual formula holds in infinite-codimensional Fourier-hole spaces for \(\Lambda(2)\) holes, using the coefficient interpolation in the companion *Extreme points survive deletion of a \(\Lambda(2)\) set of Hardy coefficients*.

Let \(m\) be Haar probability on the circle. For \(f\in X\subset H^\infty\), \(\|f\|_\infty\le1\), and \(\delta>0\), write
\[
 M_X(f,\delta)
 :=\sup\{\|h\|_\infty:\ h\in X,\ \max(\|f+h\|_\infty,\|f-h\|_\infty)<1+\delta\},
 \qquad m_f=\operatorname*{ess\,inf}_{\mathbb T}|f|.
\]
**Theorem.** If \(X\) is any closed finite-codimensional complex subspace of \(H^\infty\), or if \(X=X_F=\{g\in H^\infty:\widehat g(n)=0\ (n\in F)\}\) for a \(\Lambda(2)\) set \(F\subset\mathbb Z_+\), then for every such \(f,\delta\)
\[
       M_X(f,\delta)=\sqrt{(1+\delta)^2-m_f^2}.                \tag{1}
\]
In particular for a unit-norm \(f\), the infimum of admissible \(\varepsilon\) in Dyakonov's definition is \(\sqrt{1-m_f^2}\). For \(n_0\ge1\) and \(0<\eta,\gamma<1\), his quantity in Theorem 1.2 is therefore
\[
       \varepsilon^*(n_0,\eta,\gamma)=\sqrt{1-\eta^2}.
\]

## 1. A common approximate extremizer before correction

The parallelogram identity on the circle gives the upper bound in (1) for any subspace. For the lower bound, choose a point \(c\) in the essential range of \(f\) with \(|c|=m_f\). Such a point exists: the essential range is a nonempty compact subset of the closed unit disk, and the minimum of modulus there equals its essential infimum. Fix a radius \(R\) with \(1<R<1+\delta\). We will produce \(h\) with the strict midpoint constraints and norm arbitrarily close from below to
\[
        s_R:=\sqrt{R^2-|c|^2}.
\]
Let \(L=\{w\in\mathbb C: |c+w|<R,\ |c-w|<R\}\). It is a convex Jordan domain containing zero. A point \(w_*\) on its boundary has modulus \(s_R\): if \(c\ne0\) choose \(w_*\) perpendicular to \(c\) of that modulus, and for \(c=0\) choose any \(w_*\) of modulus \(R\). By the Riemann mapping theorem and boundary extension for a Jordan domain, choose a conformal map \(q:\mathbb D\to L\) with \(q(0)=0\) and \(q(1)=w_*\) (a rotation of the disk achieves the latter). For any small \(\epsilon>0\), first take \(r<1\) close enough to one, then truncate \(q(rz)\) uniformly on the closed disk. This gives a polynomial \(Q\) with \(Q(0)=0\),
\[
  |Q(1)|>s_R-\epsilon,\qquad
  \max\{|c+Q(z)|,|c-Q(z)|\}\le R+\epsilon
       \quad(|z|\le1).                                      \tag{2}
\]
Thus both lens constraints are uniform under the approximation, not just the value at one.

Let \(E=\{\zeta:|f(\zeta)-c|<\epsilon\}\), which has positive Haar measure by the essential-range choice. We will choose a positive-measure \(E'\subset E\) (all of \(E\) suffices in the Fourier case). Let \(A\) be outer with \(|A|=1\) on \(E'\) and \(|A|=\rho\) elsewhere, for a fixed \(\rho\in(0,1)\) as small as required. Put \(p_N(z)=Q(A(z)z^N)\), \(N\) a positive integer. On \(E'\), (2) gives \(\max|f\pm p_N|\le R+2\epsilon\). Off \(E'\), its bound is \(1+\sup_{|z|\le\rho}|Q(z)|\), and this supremum can be made arbitrarily small as \(Q(0)=0\). In particular both bounds fit strictly below \(1+\delta\), with room for a uniform correction smaller than \(\epsilon\), by taking \(3\epsilon<1+\delta-R\) and \(\sup_{|z|\le\rho}|Q(z)|<\epsilon\).

Uniformly for all sufficiently large \(N\), \(\|p_N\|_\infty>|Q(1)|-\epsilon\). Indeed the pushforward of \(m|_{E'}/m(E')\) by \(\zeta\mapsto A(\zeta)\zeta^N\) is a probability measure on the unit circle. Its \(k\)-th Fourier moment for \(k\ne0\) tends to zero by the Riemann–Lebesgue lemma applied to the fixed integrable function \(\mathbf1_{E'} A^k\); negative powers here are defined on \(E'\), where \(|A|=1\). These probability measures hence converge weakly to Haar. Any fixed open arc near 1 where \(|Q(z)|>|Q(1)|-\epsilon\) then has positive mass for every sufficiently large \(N\). The norm lower bound follows from a positive-measure preimage. This argument does not require an interval of near-constant boundary values of \(f\).

## 2. Arbitrary finite-codimensional constraints

Write \(X=\bigcap_{j=1}^s\ker\varphi_j\) for bounded complex-linear functionals on \(H^\infty\). The map \(\Phi:g\mapsto(\varphi_j(g))_j\) has finite-dimensional image, so choose a linear right inverse on that image with \(\|J y\|_\infty\le C\max_j|y_j|\) for some finite \(C\) (choose preimages of a basis). If \(s=0\), no correction is needed. We show that the \(p_N\) above can be made to satisfy \(\max_j|\varphi_j(p_N)|<\epsilon/(C+1)\).

Extend each functional to \(L^\infty(m)\) by Hahn–Banach and write its representing complex bounded charge as \(u_j\,dm+\mu_j\) by the Yosida–Hewitt decomposition, where \(u_j\in L^1\) and the total variation \(|\mu_j|\) is purely finitely additive. All the charges vanish on Haar-null sets (they act on equivalence classes). A positive purely finitely additive charge \(\nu\) can put all but an arbitrarily small amount of its mass on a set of arbitrarily small Haar measure. For clarity, the infimum of \(\nu\) and \(m\) in the lattice of bounded finitely additive positive charges is zero: it is dominated by \(m\), hence countably additive, and dominated by \(\nu\), hence zero from purity. At the whole circle the lattice-infimum formula gives \(\inf_V(\nu(\mathbb T\setminus V)+m(V))=0\). The formula follows directly by defining that infimum on each measurable subset using its two-set partitions; finite additivity follows by splitting or combining these partitions, and the resulting charge is the largest common lower bound. This proves the stated small-set property without treating the singular charges as countably additive Dirac masses.

Using the property for each of the finitely many \(|\mu_j|\), choose a union \(V\) of Haar measure less than \(m(E)/2\) with all \(|\mu_j|(\mathbb T\setminus V)\) as small as desired. Use \(E'=E\setminus V\) in §1. Then on \(V\) one has \(|p_N|\le\sup_{|z|\le\rho}|Q(z)|\), and on the whole circle \(|p_N|\le\|Q\|_{C(\overline{\mathbb D})}\). Thus
\[
 \left|\int p_N\,d\mu_j\right|\le
     \sup_{|z|\le\rho}|Q(z)|\,|\mu_j|(\mathbb T)
       +\|Q\|_{C(\overline{\mathbb D})}\,|\mu_j|(\mathbb T\setminus V).
\]
First choose \(V\), then \(\rho\), making this as small as desired for all \(N\) and \(j\). The countably additive terms tend to zero as \(N\to\infty\): \(p_N=\sum_{\ell=1}^D q_\ell A^\ell z^{\ell N}\) has no zero-power term, and \(u_j A^\ell\in L^1\) for each of the finitely many \(\ell\). Hence take large \(N\), set \(h=p_N-J\Phi(p_N)\), and use \(\|J\Phi(p_N)\|_\infty<\epsilon\). Then \(h\in X\), both strict midpoint inequalities hold by §1, and \(\|h\|_\infty>s_R-3\epsilon\). Let \(\epsilon\downarrow0\) and then \(R\uparrow1+\delta\). This proves (1) without assuming weak-* continuity of the finite-codimension constraints.

## 3. The \(\Lambda(2)\)-hole case

Here \(E'=E\) suffices. By the companion theorem the restriction map \(T:H^\infty\to\ell^2(F)\) has uniformly bounded solutions. To make \(Tp_N\) small, pick a fixed large \(W\) so that the coefficient tails past \(W\) in each \(A^\ell\), \(1\le\ell\le D\), are small in \(H^2\). There are arbitrarily large \(N\) for which
\[
        F\cap[\ell N,\ell N+W]=\varnothing
           \quad\text{for every }1\le\ell\le D .              \tag{3}
\]
Indeed \(F\) has a uniform bound on the length of its arithmetic progressions by the Dirichlet-kernel/Rudin \(\Lambda(2)\) estimate in the companion. If (3) were false for every sufficiently large \(N\), color each such \(N\) by one of finitely many pairs \((\ell,a)\), with \(1\le\ell\le D,\ 0\le a\le W\), for which \(\ell N+a\in F\). A monochromatic long progression in a sufficiently long interval by van der Waerden maps under \(N\mapsto\ell N+a\) to a progression in \(F\) of the same length, a contradiction. This is simultaneous for all polynomial powers and uses no unrelated assumption about gaps at their multiples.

For such \(N\), the \(\ell^2\) norm of \(T(z^{\ell N}A^\ell)\) is bounded by that of the coefficient tail past \(W\) of \(A^\ell\). It follows by the triangle inequality that \(\|Tp_N\|_2\) is small enough to solve \(Tg=Tp_N\) with \(\|g\|_\infty<\epsilon\), by increasing \(W\) before picking \(N\). Take \(h=p_N-g\). The norm peak in §1 is valid for all large \(N\), hence on these allowed \(N\) as well, and the same strict midpoint and norm bounds prove (1).

## 4. Exact comparison to the published question

Dyakonov calls \(\varepsilon\) admissible if some \(\delta>0\) forces \(\|g\|_\infty<\varepsilon\) when both midpoint shifts have norm \(<1+\delta\). By (1) the infimum of such \(\varepsilon\) is \(\sqrt{1-m_f^2}\), not just a pair of bounds. His Theorem 1.2 then takes the infimum of this individual quantity over \(\Phi\) of cardinality \(n_0\) and unit-norm \(f\in\cap_{\varphi\in\Phi}\ker\varphi\) satisfying \(m\{|f|\le\eta\}\ge\gamma\). All such \(f\) have \(m_f\le\eta\), so our equality gives the lower bound \(\sqrt{1-\eta^2}\). His original upper example (first \(n_0\) coefficients removed, times an outer function of modulus \(\eta\) on a set of measure \(\gamma\) and one elsewhere) has \(m_f=\eta\) and still gives equality. The exact quantity is thus independent of \(n_0,\gamma\) in their specified ranges. This closes the quantitative gap in closing remark (2), not the separate question about \(H^1\) or exposed points. Targeted searches for the individual sharp formula or exact \(\varepsilon^*\) did not locate a prior result. Strong extreme-point stability in finite codimension itself is due to Dyakonov.
