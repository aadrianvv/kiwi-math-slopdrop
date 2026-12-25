# Unequal Durfee sides: the two actual prefix comparisons before pinning sizes

**Status:** paper corollary of [the ordinary one-pair coefficient](R007-ORDINARY-LEADING-COEFFICIENT.md). The common-side criterion is a theorem for diagrams of the *same area*. Below, before sizes are fixed, we price its two explicit finite sets of prefix inequalities; we do **not** call this the final probability of dominance.

## A drifting one-pair wall

In the notation of the ordinary coefficient proof put \(E(s)=\{H(k)\ge s k/\sqrt d\ \forall k\le d\}\). Along any \(d\to\infty\), \(d/M\to\lambda\in[0,1]\), \(s_d\to s\in\mathbb R\),
\[
 (d+1)^\theta\Pr(E(s_d))\ \longrightarrow\ c_\lambda(s),\qquad 0<c_\lambda(s)<\infty.
\]
The function \(s\mapsto c_\lambda(s)\) is nonincreasing and continuous. It is not assumed to be symmetric. The sharper finite-cut threshold \(k/M\) corresponds to \(s_d=\sqrt d/M\to0\).

Here are the changes in the proof. At entrance cuts the threshold tends to zero. At an integer log-time \(t=\log k\), its effect on the normalized discrepancy is at most \(|s_d|\sqrt{k/d}/2\le C|s_d|\exp(-\rho(t)/2)\), where \(\rho(t)=\min(t,T-t)\); the decay also holds for the linearly interpolated cut. Thus an omitted middle cut still incurs the same summable contact cost, with \(|s_d|\) added to the fixed amplitude. On the compact exit it is the deterministic, uniformly convergent function \(x\mapsto s x\) after rescaling by \(\sqrt d\). The free Gaussian shift in the independent-reserve proof moves the minimum of *all* these drifted cuts by the same amount, so the same \(C_a\delta\) smoothing bound applies. For removal of the wall condition start dyadic peeling at height \(D\ge C(1+|s_d|)\), rather than at height 1. Leaving a height-\(D\) wall then costs discrepancy at least \(\frac12D e^{-\eta\rho}\). In particular \(\Pr(E(s))\le C(1+|s|)^\alpha Z_T\) uniformly, with the same polynomial soft-wall exponent (enlarging \(C\) if necessary). The retained-cap limit and the escape errors are uniform on compact slope ranges. The assertion for every moving sequence \(s_d\to s\) implies continuity, by choosing a diagonal \(d_j\) for any sequence of fixed slopes \(s_j\to s\); monotonicity follows by event inclusion.

For strict positivity for any fixed \(s\), use \(m=\lfloor d/2\rfloor\). On indices \(i\le m\) impose the *ordinary* zero-drift nonnegative event, of mass \(\gg(m+1)^{-\theta}\); for \(k>m\) its contribution remains the same nonnegative terminal value. On the independent last half put \(V_i=(i/M)(Y_i-X_i)\), with zero mean and variance bounded above and away from zero. The ordinary partial-sum path \(d^{-1/2}\sum_{m<i\le du}V_i\) has positive limiting probability to lie in a fixed small uniform neighborhood of a sufficiently steep increasing straight line starting at \(u=m/d\). This follows, for example, by the native all-prefix Gaussian coupling with normalized error \(o(1)\), followed by the continuous, nondegenerate Gaussian clock on this compact interval and the positive Brownian tube probability for a linear path. The endpoint heat profile is uniformly nondegenerate also at \(\lambda=0\). Abel summation with the **decreasing weights** \(w_i=\min(1,k/i)\) shows that a sup error \(\delta\) in that partial-sum path changes its weighted terminal sum by at most \(\delta\,w_{m+1}\) (the coefficients telescope to \(w_{m+1}\)). This is at most \(2\delta k/d\). The comparison to a straight line of slope \(L\) gives weighted area at least \(L(d-m)k/d^2\), simultaneously for every \(1\le k\le d\). Choosing \(L\) large puts this last-half contribution, in units of \(\sqrt d\), above \(s_d k/d\) irrespective of the lower-half path. Independence is used only in this ordinary unpinned positivity argument.

## The true two comparisons at typical unequal sides

Take two independent Gibbs partitions with their sides fixed at \(d+w\) and \(d\), where \(w\ge0\), \(d/M\to\lambda\in(0,1)\), \(w/\sqrt d\to u\ge0\). Write \(C_1,C_2\) for the total *multiplicities*, not the weighted areas, of the longer partition's two excess wings \(d<i\le d+w\). For all \(k\le d\) their contributions to the two inequalities are exactly \(+k(w+C_1)\) and \(-k(w+C_2)\); see [the native finite unequal-side identity](KiwiLean/R007/UnequalPairedPaths.lean). Conditioned on those two tail counts, the remaining contrasts for the row and reversed column are independent and each is a genuine ordinary two-wing comparison. The threshold slopes in their normalized \(H(k)\) are
\[
  -\sqrt d(w+C_1)/M,\qquad+\sqrt d(w+C_2)/M.
\]
The common-side tests have joint asymptotic
\[
 (d+1)^{2\theta}
 \Pr(\text{all actual common row and reverse-column prefix inequalities}\mid
                  d+w,d)
 \ \longrightarrow\
 c_\lambda(-t)c_\lambda(t),\qquad
 t=\frac{\lambda}{1-e^{-\lambda}}\,u .
\]

Indeed the extra counts are independent geometric variables with mean tending uniformly to \(1/(e^\lambda-1)\) and a common bounded exponential moment in a neighborhood of zero. For any fixed \(\delta>0\), Bernstein's elementary exponential-moment bound gives
\(\Pr(|C_j-\mathbb E C_j|>\delta\sqrt d)\le 2\exp(-c_{\lambda,u,\delta}\sqrt d)\) since \(w=O(\sqrt d)\); for \(w=0\) the assertion is exact. This probability stays negligible after multiplying by the full inverse rare scale. On the complementary event the two slopes lie between deterministic \(o(1)+O_\lambda(\delta)\) perturbations of \(\mp t\). Event monotonicity, the one-pair limits and then \(\delta\downarrow0\) yield the product. If the opposite partition has longer side, the two slopes exchange roles and the same product results. For typical side deviations \((d_i-bM)/\sqrt M\to v_i\), \(b=\log2\), this means \(t=\sqrt b\,|v_1-v_2|/(1-e^{-b})\).

The product here is **not** asserted after conditioning on either exact integer area. That step still has to price both terminal charges jointly with these rare events; the two constraints link the very two contrasts that were independent in the ordinary product law.
