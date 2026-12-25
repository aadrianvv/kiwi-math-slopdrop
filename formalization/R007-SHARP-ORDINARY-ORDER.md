# Two-sided sharp order for the actual unconditioned Durfee comparisons

**Scope.** This is an analytic interface proof, not a fully replayed Lean theorem. It controls original geometric arrays *before* fixing partition area. It neither asserts convergence of their rescaled probabilities nor derives a new ranked conjecture from a Gaussian surrogate.

Use the notation of [the all-cuts lower proof](R007-SHARP-ORDINARY-LOWER.md): two independent Boltzmann wings of side \(d\), inverse temperature \(1/M\), \(M\ge d\), and
\[
H(k)=M^{-1}\sum_{i=1}^{d}\min(k,i)(Y_i-X_i),\qquad
E=\{H(k)\ge0\text{ for every }1\le k\le d\}.
\]
Uniformly in \(M\ge d\), there exist numerical \(0<c<C<\infty\) such that, for all large \(d\),
\[
c(d+1)^{-\theta}\le\Pr(E)\le C(d+1)^{-\theta}.
\]
The lower still holds with \(H(d)\ge c'\sqrt d\). The same two-sided order holds if all cuts instead require \(H(k)\ge k/M\) (the stricter pre-area graphical inequalities). On four unconditioned independent wings of the *same* side \(d\), two disjoint signed pair comparisons have joint order \((d+1)^{-2\theta}\). The last assertion is about literal finite prefix inequalities only, not dominance after fixing two areas.

## 1. Uniform relative error for the continuous query path

Put \(T=\log(d+1)\), \(\rho(t)=\min(t,T-t)\); \(U\) is the actual finite one-sheet white process and \(Z=\Pr(A_0)\), \(A_D=\{U(t)\le D e^{-\eta\rho(t)},\,0\le t\le T\}\). Extend the unnormalized cuts from integers piecewise affinely, with \(H(d+1)=H(d)\), and let \(V(t)=-H(e^t)/(2 e^{t/2})\); then \(E=\{V(t)\le0\text{ on }[0,T]\}\). Physical wing names are interchanged *before* retention, as in the lower proof, to obtain this sign.

On the same coupling, for all sufficiently small fixed \(\eta>0\), every sufficiently large even \(p\), all \(D\ge0\) and \(w\ge1\),
\[
\Pr\!\left(A_D\cap
 \left\{\sup_{0\le t\le T}e^{\eta\rho(t)}|U(t)-V(t)|>w\right\}\right)
 \le C_{p,\eta}w^{-p}\Pr(A_D). \tag{a}
\]
To see this first on integer cuts, apply the three packet estimates in the lower proof on the *larger* actual retained event \(A_D\). The conditional local likelihood bound is uniform over all nonnegative walls, so the very same sampler, independent of \(D\), gives the packet-envelope tails used there. Choose the envelope ratio \(r\in(2^{-1/192},1)\) with \(r<e^{-\eta}\). Summing those tails over two-ended packet depths, not over the cuts, controls every integer discrepancy by \(Cw r^{\lfloor\rho(\log k)\rfloor}\). The two adjacent integer error terms on each interpolated interval have nonnegative coefficients summing to at most one. Replacing either endpoint depth by the depth at a point of the interval loses at most one power of \(r\), since \(\rho\) is 1-Lipschitz and the adjacent log-times differ by at most \(\log 2\). At the final extra integer \(d+1\), the arrays and every constituent cut weight have their terminal value; to pass from the Gaussian readout at \(d\) to \(d+1\) requires only the final-cell loading of absolute size at most \(1/d\), as both kernels coincide on \([1,d]\).

For the residual at each cell use the identity in [one-cell interpolation](R007-ONE-CELL-GRID-TRANSFER.md). The *single* ordinary packet envelope controlling all its unnormalized cell errors has \(L^{2p}\)-norm bounded by a constant independent of packet start \(L\). It is a Borel function of the white sheet restricted to that one packet (rational observations suffice by continuity). Thus (5) transfers its \(p\)-th moment on \(A_D\) at cost \(C_p\Pr(A_D)\), uniformly in \(D\). After normalization, the scale is \(O_p(L^{-1/2})\), no larger than the three existing scales. Including the possible final-cell term in that last packet changes only the moment constant. The same convergent packet sum proves (a), absorbing the fixed factor in \(w\). [Local full-sheet retained bound](https://github.com/aadrianvv/kiwi-math-slopdrop/tree/7bce7ad8e67c94d774f6122593fb44e73b9fa738/formalization/KiwiLean/R007).

## 2. Upper bound without absolute-probability error

For fixed \(\eta\) the finite Gaussian soft-wall bound gives \(\Pr(A_D)\le C_\eta(1+D)^\alpha Z\), uniformly in \(T,D\). Fix \(p>\alpha\) as in (a). On
\(E\cap(A_{2^{h+1}w}\setminus A_{2^hw})\) the discrepancy in (a) is strictly greater than \(2^hw\), since \(V\le0\). Applying (a) **at the larger wall** and using the polynomial bound gives
\[
\Pr\!\left(E\cap(A_{2^{h+1}w}\setminus A_{2^hw})\right)
 \le C (2^hw)^{\alpha-p}\,Z,\qquad h\ge0,\quad w\ge1.
\]
At fixed \(T\), continuity on the compact interval implies \(A_{2^hw}\uparrow\Omega\) up to a common null set. Hence
\[
\Pr(E\setminus A_w)\le C' w^{\alpha-p} Z. \tag{b}
\]
For \(w=1\), the same polynomial Gaussian bound for \(\Pr(A_1)\) gives \(\Pr(E)\ll Z\). The matching [all-cuts lower bound](R007-SHARP-ORDINARY-LOWER.md) is already for these identical arrays, with cash left at the terminal cut. Finally \(Z\sim C_0 (d+1)^{-\theta}\) with \(C_0>0\) by the actual finite-window hard prefactor. At no stage does an absolute \(o(1)\) get divided by \(Z\).

Increasing \(Y_1\) by \(d\) raises **every** unnormalized cut by \(d\ge k\). The injective modification multiplies the product geometric mass by exactly \(e^{-d/M}\ge e^{-1}\), which gives the lower bound for all stricter cuts. The upper is immediate by inclusion. This modification does change area and is *not* used after exact conditioning. The two disjoint-test statement follows solely from independence under the ordinary four-wing product law before any conditioning.

**What (b) adds.** For fixed sufficiently large \(w\), a positive constant fraction of the correct rare scale survives both the *original* all-cut test and the finite soft wall. The missing full equivalent is the limit of that accepted fraction through the actual growing endpoints, followed by exact-size weighting; the two-sided order or the Gaussian prefactor in isolation does not supply that limit.
