# Exposed points of finite-codimensional Hardy balls

17 December 2026. Research draft. This answers [Dyakonov, *Inner Functions as Strongly Extreme Points: Stability Properties* (2023), Section 3, concluding question (1)](https://arxiv.org/pdf/2301.11162#page=8), which asks if the Amar–Lederer exposed-point criterion for \(H^\infty\) survives arbitrary finitely many bounded linear constraints. It does. The norm geometry used here differs from the companion sharp midpoint radius; only one-sided supporting faces enter this proof.

**Theorem.** Let \(X\) be any closed finite-codimensional complex-linear subspace of \(H^\infty(\mathbb D)\) with the supremum norm. A unit-norm \(f\in X\) is exposed in the closed unit ball of \(X\) if and only if
\[
           m\{\zeta\in\mathbb T:|f(\zeta)|=1\}>0,              \tag{1}
\]
where \(m\) is Haar probability and boundary values are interpreted almost everywhere. The norming and constraining functionals need not be weak-* continuous.

If (1) holds, the functional averaging \(g\bar f\) over this set and dividing by its measure has norm one and attains 1 at \(f\). Equality in real part for \(\|g\|_\infty\le1\) forces \(g=f\) on that set and hence everywhere by analytic uniqueness. This direction is the classical easy half and works in any subspace.

## 1. Two facts about the duals

We use the bilinear pairing with \(L^1\); the weak-* predual of \(H^\infty\) is \(L^1/H^1_0\), \(H^1_0=zH^1\). Each coset has a representative of minimal \(L^1\) norm. Indeed if \(u+v_j\), \(v_j\in H^1_0\), is a minimizing sequence, the measures \(v_j\,dm\) are bounded in total variation. Take a subsequential weak-* limit against \(C(\mathbb T)\). Its nonpositive Fourier coefficients are zero by continuity of the corresponding character tests, so by F. and M. Riesz it is \(v\,dm\) with \(v\in H^1_0\). Lower semicontinuity of total variation of \((u+v_j)\,dm\) gives the infimum at \(u+v\). Consequently:

*If \(|f|<1\) almost everywhere and \(\|f\|_\infty=1\), no nonzero weak-* continuous linear functional on \(H^\infty\) attains its norm at \(f\) even in real part.* Apply the minimal representative and strict inequality \(\operatorname{Re}\int f u\,dm\le\int |f||u|\,dm<\int|u|\,dm\) for \(u\ne0\).

For an arbitrary \(L^\infty\)-dual functional, use its bounded charge representation and the Yosida–Hewitt decomposition \(u\,dm+\mu\) into countably additive (with \(u\in L^1\)) and purely finitely additive parts (the total variation \(|\mu|\) is pure). These charges vanish on \(m\)-null sets, since they act on \(L^\infty(m)\). A positive pure charge \(\nu\) is concentrated, up to any desired charge error, on sets of arbitrarily small \(m\)-measure: the lattice infimum \(\nu\wedge m\) vanishes. Indeed that infimum is dominated by \(m\), hence countably additive, and dominated by \(\nu\), hence zero by purity. Explicitly, at a set \(S\) the infimum is \(\inf_{V\subseteq S}[\nu(S\setminus V)+m(V)]\); finite additivity follows by splitting and combining two-set partitions, and the charge is the largest common lower bound. This also verifies norm additivity of the decomposition here. For a small set \(V\) carrying most of \(|\mu|\), restrict \(u\,dm+\mu\) to \(V\) and its complement and use the reverse triangle inequality separately. This gives a lower bound
\[
 \|u\|_1+|\mu|(\mathbb T)-2\int_V|u|\,dm-2|\mu|(\mathbb T\setminus V),
\]
which tends to the sum; the upper bound is the triangle inequality. Thus a norm-one functional on \(L^\infty\) attaining 1 in real part at \(f\) with \(|f|<1\) almost everywhere must be purely finitely additive: otherwise the same strict inequality for its \(L^1\) part contradicts the norm sum.

## 2. Gluing to a prescribed pure-charge face

**Lemma.** Let \(\nu\) be any positive bounded pure charge vanishing on \(m\)-null sets. Let \(f,u\in H^\infty\) with \(\|f\|_\infty\le1\) and \(\|u\|_\infty<1\). There are \(g_j\in H^\infty\), \(\|g_j\|_\infty\le1\), converging weak-* to \(u\) and satisfying \(\int |g_j-f|\,d\nu=0\) for every \(j\). The construction can use the same analytic gluing functions for a finite family of \(u\)'s whose norms are bounded above by a common \(r<1\).

To prove it, choose measurable \(A_k\) with \(m(A_k)\le 2^{-k}\) and \(\nu(\mathbb T\setminus A_k)\le2^{-k}\). For the nested sets \(V_k=\bigcup_{\ell\ge k}A_\ell\), one has \(m(V_k)\le2^{1-k}\) and \(\nu(\mathbb T\setminus V_k)=0\) by comparing to every \(A_\ell\) in the tail (no countable additivity of \(\nu\) needed). Set \(U=\sum_{k\ge1}\mathbf1_{V_k}\in L^1(m)\), using any finite representative on the \(m\)-null set where the sum is infinite. Thus for every finite \(M\) and positive integer \(j\),
\[
       \nu\{U/j<M\}=0.                                       \tag{2}
\]
Take the analytic Herglotz integral \(H(z)=\int(\zeta+z)/(\zeta-z)\,U(\zeta)\,dm(\zeta)\), so \(\operatorname{Re}H\ge0\), and \(\operatorname{Re}H(r\zeta)\to U(\zeta)\) almost everywhere as \(r\uparrow1\) by Poisson boundary convergence.

Choose \(0<r_0<1\) with \(\|u\|_\infty\le r_0\) (or larger than every norm in the finite family). The open lens \(\mathcal L=\{w:|w|+r_0|1-w|<1\}\) is bounded convex with nonempty interior containing zero; its boundary is Jordan and contains 1. Choose a conformal map \(\tau\) of the right half-plane to \(\mathcal L\) with \(\tau(1)=0,\ \tau(\infty)=1\). Indeed the Cayley map \(z\mapsto(z-1)/(z+1)\) sends those source points to 0 and 1, and a disk map for the lens may be rotated and continuously extended to the boundary to match them. In particular \(\tau(w)\to1\) uniformly as \(|w|\to\infty\) within the right half-plane. Define
\[
 h_j(z)=\tau(1+H(z)/j),\qquad
 g_j(z)=f(z)h_j(z)+u(z)(1-h_j(z)).
\]
The argument of \(\tau\) has real part at least 1. The defining inequality of \(\mathcal L\) and the norm bounds give \(|g_j(z)|\le |h_j(z)|+r_0|1-h_j(z)|\le1\). The \(h_j\) tend to zero locally uniformly in the disk, and so \(g_j\to u\) locally uniformly with a common norm bound. This implies weak-* convergence on the boundary, by testing trigonometric polynomials via the Fourier coefficients and then approximating \(L^1\).

It is crucial that the agreement in the pure charge is exact. Fix \(j\) and \(\epsilon>0\), and choose \(M\) sufficiently large that \(|\tau(w)-1|<\epsilon\) whenever \(\operatorname{Re}w>M\). At Haar-almost every boundary point where \(U/j\ge M+1\), radial convergence of the real part of \(H/j\) and the bounded analytic radial limits of \(h_j\) imply \(|h_j-1|\le\epsilon\). By (2) and the Haar-null insensitivity of \(\nu\), this bound holds outside a \(\nu\)-null set. Integrating and taking \(\epsilon\downarrow0\) gives \(\int|h_j-1|\,d\nu=0\), and then \(\int|g_j-f|\,d\nu=0\). There is no assertion that an analytic \(h_j\) equals 1 on a set of positive Haar measure. This proves the lemma.

## 3. A second point with the same value of any norming functional

Suppose now that \(f\in X,\ \|f\|_\infty=1\) and (1) fails. Fix an arbitrary real norm-one functional attaining 1 at \(f\) on \(X\). Equivalently take its complex-linear extension as real part; the norms agree and its value at \(f\) is 1. Extend it norm-preservingly to \(L^\infty\) and write \(\lambda\) for its representing charge. By §1, \(\lambda\) is purely finitely additive. Write \(X=\bigcap_{i=1}^s\ker\varphi_i\) for complex-linear bounded constraints, extend each to \(L^\infty\), and represent each by \(a_i\,dm+\mu_i\) as in §1. Put \(\nu=|\lambda|+\sum_i|\mu_i|\), still pure (pure charges are the disjoint band to countably additive charges). Equivalently use the carrier construction in the lemma for all charges at once with finite unions of their small sets. Write
\[
      \Psi(g)=\big(\int a_i g\,dm\big)_{i=1}^s,\quad
      Y=\Psi(H^\infty),\quad x=\Psi(f).
\]
The point \(x\) is in the relative interior, in \(Y\), of \(\Psi(\operatorname{ball}(H^\infty))\). This image is compact convex by weak-* compactness and weak-* continuity. It spans \(Y\) and contains a neighborhood of zero there by a finite-dimensional right inverse. A supporting real functional at a relative-boundary point \(x\) would give a nonzero weak-* continuous functional on \(H^\infty\) attaining its real maximum over the unit ball at \(f\). Its complex-linear real-part representation would then attain its norm there, impossible by §1. This proves the interior assertion.

Take \(u_0\in H^\infty\) with \(\|u_0\|_\infty<1\) and \(\Psi(u_0)=x\), by stretching \(x\) slightly in that interior and scaling back (or taking \(u_0=0\) if \(x=0\)). Since \(u_0\ne f\), choose \(z_0\in\mathbb D\) where they differ, and let \(d_0=|u_0(z_0)-f(z_0)|>0\). When \(Y\ne0\), use a finite-dimensional linear right inverse of \(\Psi\) to choose finitely many small perturbations \(u_i\) of \(u_0\) with \(\|u_i\|_\infty<1\), \(|u_i(z_0)-u_0(z_0)|<d_0/4\), and \(x\) in the interior of the nondegenerate real simplex with vertices \(\Psi(u_i)\) in \(Y\). If \(Y=0\), use only \(u_0\).

Use §2 for all these \(u_i\) with the same \(\nu\), and pick one sufficiently late index to obtain \(g_i\) in the unit ball agreeing with \(f\) in charge \(L^1(\nu)\), with \(\Psi(g_i)\) still surrounding \(x\) in their convex hull and \(|g_i(z_0)-u_0(z_0)|<d_0/2\). The first claim is stability of the strictly positive barycentric coordinates of \(x\) under a small perturbation of a nondegenerate simplex; the second follows from locally uniform convergence. Choose nonnegative coefficients summing to one giving \(g=\sum_i t_i g_i\) with \(\Psi(g)=x\). Then \(g\) lies in the unit ball and differs from \(f\) by the point evaluation. Agreement for all \(\mu_i\) combined with \(\Psi(g)=\Psi(f)\) gives \(\varphi_i(g)=\varphi_i(f)=0\), so \(g\in X\). Agreement for \(\lambda\) gives \(\lambda(g)=\lambda(f)=1\). No norming functional can expose \(f\), completing the proof.

**Scope and prior.** Amar–Lederer (1971) cover the ambient Hardy space; Dyakonov explicitly asks about the finite-codimensional converse in the linked 2023 concluding question. Targeted searches for that question and for exposed points under finite Hardy constraints did not locate the statement above. The Yosida–Hewitt decomposition and F. and M. Riesz are classical inputs. This theorem concerns exposed points, not strong exposure or exposed-point classification in arbitrary infinite-codimensional models.
