# Optimal volume cost of programming Steklov conductivity by small graphs

Research draft, 18 December 2026. Independently checked in draft; external novelty review pending. A sharp-cost companion to the [flat programmable-tensor theorem](steklov-fixed-boundary-programmable-conductivity.md). It improves the earlier volume cost \(\int\operatorname{tr}B\) to the exact optimal cost, in the bulk-energy sense below. The original non-graph fixed-boundary existence question has the distinct relative-embedding predecessor cited in those notes; the result here imposes a fixed graph topology and exact spectral scaling. The ball corollary is sharp independently of whether only spectra or full bulk energies are known.

## 1. Statement; sharp spectral constant on balls

Let \(n\ge3\) and let \(\Omega\subset\mathbb R^n\) be a bounded connected smooth domain. For a smooth uniformly positive definite symmetric matrix field \(B(x)\) set
\[
 \mathfrak c(B)=\max\!\left\{\lambda_{\max}(B),\frac{\operatorname{tr}B}{n-1}\right\}.
\]
There are smooth graphs \(G_H\) of heights \(f_H\) over \(\overline\Omega\) with \(f_H=0\) near the entire boundary and \(\|f_H\|_\infty\to0\), such that for all \(k\ge0\)
\[
 \frac{\sigma_k(G_H)}H\longrightarrow\sigma_k(B,\Omega),\qquad
 \frac{\operatorname{Vol}_n(G_H)}H\longrightarrow
                      \int_\Omega\mathfrak c(B(x))\,dx.                 \tag{1}
\]
Here the effective quadratic energy is \(\int_\Omega\nabla u\cdot B\nabla u\), with Euclidean boundary measure, and the normalized graph energies Mosco-converge to this bulk energy on \(L^2(\Omega)\). The displayed cost is minimal even among sequences whose normalized graph energies merely satisfy the bulk lower limit on each **fixed smooth compactly supported** test function. This is not claimed from spectral convergence alone on an arbitrary domain.

For \(\Omega=B_R^n\), there is also an unconditional sharp spectral statement:
\[
 \sup_{\substack{(G_j)\text{ flat-boundary graphs over }B_R^n\\
                  \operatorname{Vol}(G_j)\to\infty}}
    \limsup_j\frac{\sigma_1(G_j)}{\operatorname{Vol}(G_j)}
         =\frac{n-1}{|\partial B_R^n|R^2}.                              \tag{2}
\]
The lower construction can have heights tending uniformly to zero and all spectral levels converging after the same normalization. Indeed choose \(B=I\) in (1), giving \(\sigma_1(B,B_R)=1/R\) and cost \(n|B_R|/(n-1)\). For the upper bound let \(v=\nabla f\). In graph coordinates the conductivity and volume density are
\[
 \mathcal A(v)=\sqrt{1+|v|^2}\,I-\frac{v\otimes v}{\sqrt{1+|v|^2}},
 \qquad d(v)=\sqrt{1+|v|^2}.
\]
The coordinate functions are admissible boundary-mean-zero tests, and \(\sum_i\|x_i\|_{L^2(\partial B_R)}^2=|\partial B_R|R^2\). The smallest corresponding Rayleigh quotient is at most the ratio of the sums, so
\[
 \sigma_1(G)\le \frac{\int_{B_R}\operatorname{tr}\mathcal A(v)}
                     {|\partial B_R|R^2}
 \le \frac{(n-1)\operatorname{Vol}(G)+|B_R|}{|\partial B_R|R^2}.
\]
The last step uses the exact transverse eigenvalues \(d(v)\) and one longitudinal eigenvalue \(1/d(v)\) (also valid at \(v=0\)).

## 2. Two periodic building blocks at fixed \(H\)

Let \(P_S\) be the orthogonal projection onto a nonempty proper coordinate subspace \(S\) of \(\mathbb R^n\), using a chosen orthonormal frame, not necessarily rational in the ambient standard coordinates. All profiles below are periodic in that chosen frame. At amplitude \(c>0\) the graph height profile on fast scale \(\varepsilon\) is \(H\varepsilon c\,\psi(y)\), \(y=x/\varepsilon\) in the chosen frame. Its cell conductivity and volume density after division by \(H\) are \(b_H=A(Hc\nabla\psi)/H\) and \(\rho_H=\sqrt{H^{-2}+c^2|\nabla\psi|^2}\). Normalize each profile by \(\int_{\mathbb T^n}|\nabla\psi|=1\), so its mean volume is between \(c\) and \(c+1/H\).

**Slabs.** Take one fixed smooth nonconstant univariate profile \(\psi(y_i)\) with that normalization, on each chosen coordinate \(i\). The effective tensor is
\[
 D_{i,H}=t_H I+(s_H-t_H)e_i\otimes e_i,\quad
 t_H=\int_{\mathbb T}\sqrt{H^{-2}+c^2|\psi'|^2},\quad s_H=H^{-2}/t_H.  \tag{3}
\]
The tangential coefficient is the arithmetic mean, and the normal one is harmonic because its scalar coefficient is \(H^{-2}/\rho_H\). The scalars \(t_H,s_H\) are exactly the same for every \(i\) at fixed \(c,H\), and \(t_H\to c,s_H\to0\). This equality at finite \(H\), not merely equality of limiting rows, is useful.

**Higher-codimension normal supports.** Take a smooth nonzero bump supported in a small ball of the perpendicular torus, independent of every \(S\)-coordinate. The support in the full torus lies inside \(\mathbb T^{\dim S}\times D_{\perp}\). Its effective tensor \(D_{S,H}\) satisfies
\[
 cP_S\preceq D_{S,H}\preceq cP_S+C_S H^{-1}I .
\tag{4}
\]
Indeed the pointwise limit \(b_\infty=c|\nabla\psi|(I-\widehat{\nabla\psi}\otimes
\widehat{\nabla\psi})\) (zero where the gradient vanishes) differs from \(b_H\) by a positive semidefinite matrix at most \(H^{-1}I\). Longitudinal averaging along each coordinate circle of \(S\), with the weight independent of that coordinate, bounds every cell energy below by \(c|P_S\xi|^2\). For the converse choose one fixed periodic corrector equal to \(-\xi\cdot y_\perp\) on the support of \(\nabla\psi\), using a smooth cutoff inside the perpendicular coordinate ball. On this support the corrected gradient is \(P_S\xi\), and the limiting coefficient vanishes elsewhere. This gives (4), with \(C_S\) independent of \(c\). There is moreover an **exact** block identity at finite \(H\): \(S\) is an eigenspace with eigenvalue \(t_{S,H}=\int\rho_H\in[c,c+1/H]\), and there are no cross terms with \(S^\perp\). For a vector \(\xi\in S\), the pointwise flux \(\rho_H\xi\) is divergence-free, so its corrector is zero and the averaged flux is \(t_{S,H}\xi\). Use one normalized bump for each possible normal dimension and coordinate subset.

## 3. Lamination realizes any constant target at the asserted cost

A periodic layered positive tensor having layer normal a coordinate \(e_j\), with that coordinate an eigenvector in each layer, homogenizes with the harmonic mean in that normal direction and the ordinary arithmetic average on its orthogonal complement, with cross terms still zero. This follows by a flux-constant one-dimensional normal corrector and zero correctors in tangential directions. In particular if the normal rows agree exactly, the full effective tensor is simply the arithmetic average.

Fix a positive definite matrix \(B\), choose its own orthonormal eigenframe, and put \(c=\mathfrak c(B)\), writing \(\lambda_i\) for its eigenvalues.

**Balanced case:** \(c=\operatorname{tr}B/(n-1)\ge\lambda_{\max}(B)\). Set \(p_i=1-\lambda_i/c\); these are nonnegative and sum to one. We want the average \(\sum_i p_iD_{i,H}\) of the slabs (3), whose limit is \(B\). If the support of \(p\) omits some \(j\), layer along that \(e_j\); all slab normal coefficients there equal \(t_H\), giving exactly the required average. If the support is full, choose a common index \(j\) and split all other indices into nonempty groups \(J_1,J_2\), possible since \(n\ge3\). Put
\[
 \alpha=\frac{\sum_{i\in J_1} p_i}{1-p_j}\in(0,1).
\]
Let the first inner mixture have mass \(p_j\) at \(j\), and \(p_i/\alpha\) on \(J_1\); the second has mass \(p_j\) at \(j\), and \(p_i/(1-\alpha)\) on \(J_2\). Each is a probability vector on a proper set of directions, so the preceding missing-axis laminate makes its arithmetic average. These averaged tensors have identical coefficients in direction \(e_j\), because both mixtures put weight \(p_j\) there. Laminate them at the outer scale along \(e_j\) with probabilities \(\alpha,1-\alpha\). This makes the exact arithmetic average \(\sum_i p_iD_{i,H}\) at finite \(H\). All its microstates have normalized mean volume \(t_H\to c\).

**Unbalanced case:** \(c=\lambda_{\max}(B)>\operatorname{tr}B/(n-1)\). Choose first axis with \(\lambda_1=c\). The vector \((\lambda_2/c,\ldots,\lambda_n/c)\) lies in the polytope \([0,1]^{n-1}\cap\{\sum x_i\le n-2\}\). Every vertex is a zero-one vector: if two coordinates were fractional one could perturb them oppositely, and if just one were fractional no active integer-sum inequality could pin it. Thus \(B/c\) is a convex combination of coordinate projections \(P_S\) containing \(e_1\) with \(1\le\dim S\le n-1\). Realize their \(D_{S,H}\) by (4) and laminate once along \(e_1\) with the same weights. All have zero cross-terms involving \(e_1\); the normal coefficients \(t_{S,H}\) may differ, but they lie in \([c,c+1/H]\), so their harmonic mean does also. The tangential averages converge to the corresponding block of \(B\) by (4). The normalized volumes are averaged with those same weights, and converge to \(c\).

In both cases, the resulting fixed-\(H\) limiting tensor \(B_{H,*}\) has \(\|B_{H,*}-B\|\le C/H\) (for \(c\) in a fixed compact positive interval) and its normalized mean volume differs from \(c\) by at most \(1/H\). The constants can be uniform over all choices of eigenframe, weights, or \(B\) in a compact uniformly positive definite class, since the profiles of (3)–(4) are fixed modulo orthogonal changes from a finite list. This calculation concerns sequentially separated scales at fixed \(H\); the order of scales is justified next.

## 4. Realizing the nested phases by smooth single-valued graphs

We give the limiting argument rather than assuming that arbitrary conductivity laminates are themselves graph conductivities. Throughout this step \(H<\infty\) is fixed. All tensors are bounded and have a common positive lower ellipticity bound depending on \(H\). At the end we make one diagonal choice in \(H\); no uniform rate for homogenization is used.

**Filling a finite phase partition.** Consider finitely many disjoint open phase regions filling \(\Omega\) up to a null set; one can use intersections of finitely many periodic layer slabs with domain patches. On each phase prescribe one of the smooth periodic graph profiles from §2, in its own frame. Choose compact cores exhausting each phase, and smooth cutoffs \(\rho_i\) in the corresponding phase, equal to one on neighborhoods of those cores and with disjoint supports. Take the single graph
\[
 f_{\varepsilon}(x)=H\varepsilon\sum_i \rho_i(x)c_i\psi_i(R_i^T x/\varepsilon).
\tag{5}
\]
Here \(R_i\) is the chosen orthogonal frame. It vanishes near the whole boundary, and its sup norm is at most \(C H\varepsilon\), with \(C\) depending on a bound for the amplitudes and the finite list of profiles. At fixed cores the cutoff derivative in (5) is \(O_H(\varepsilon)\); take \(\varepsilon\) sufficiently small even as the cores exhaust so that \(|\nabla f_\varepsilon|\le C H\), with \(C\) independent of the collars, rotations and numbers of phases. Consequently
\[
 c_0 H^{-2}I\preceq \mathcal A(\nabla f_\varepsilon)/H\preceq C_0I .
\tag{6}
\]
The normalized volume on each core averages to the mean volume of its fast profile; the total leftover volume after division by \(H\) is bounded by \(C_0\) times its Lebesgue measure.

Here are the form-limit details for this and the successive layer limits. Locally inside a phase, for every weakly \(H^1\)-converging sequence the usual periodic cell lower bound follows by testing against a smooth compactly supported vector field \(\eta\) and completing a square with the summed fields \(\eta_j(x)(e_j+\nabla\chi_j)\). The periodic corrector fluxes are divergence-free, so the fast derivative drops out in integration by parts; Rellich convergence and periodic averaging give the mixed term \(\int\nabla u\cdot D\eta\) and the quadratic term \(\int\eta\cdot D\eta\), for the cell tensor \(D\). Taking the supremum over such \(\eta\) proves the bulk lower bound there. Add the estimates on disjoint cores and exhaust all phases, discarding the nonnegative energy elsewhere. Along any sequence from (5) whose cores exhaust, every compact within a phase is eventually in the exact periodic core. For recovery of a fixed smooth \(u\), on cores add the usual linear correction \(\varepsilon\sum_j\chi_j(R_i^Tx/\varepsilon)\partial_{j,R_i}u\) cut off within that phase where \(\rho_i=1\). There it has averaged cell energy. On the transition region its leading gradient is a convex combination of the fully corrected and uncorrected gradients, so for fixed \(H\) the energy loss tends to zero with the volume of the transition. Correctors in (5) are smooth with bounded derivatives at fixed \(H\) and fixed profiles; layer correctors below are bounded Lipschitz. Derivatives of the correction cutoffs vanish in the energy limit by first sending \(\varepsilon\to0\) with the cores fixed. The correction is zero at the boundary. Taking the cores to exhaust and diagonalizing on a countable dense set of smooth tests gives the usual recovery for all \(H^1\) functions. For a fixed finite-dimensional smooth test space the correction is linear, so convergence is uniform in quadratic energy on its unit sphere by polarization. This proves both the bulk form transfer and the upper Steklov min–max comparison. The lower Steklov comparison follows from (6): take orthonormal boundary traces of the first \(k+1\) eigenfunctions, obtain weak \(H^1\) and strong \(L^2(\partial\Omega)\) limits using the boundary-trace Poincaré inequality, and apply the lower quadratic bound to all their fixed linear combinations. Boundary density and traces agree exactly with those of \(\Omega\) throughout.

**Passing from phase tensors to laminates.** On a fixed finite outer partition choose its inner layer period small and apply the same local cell lower bound and recovery inside each outer region, now for the already effective constant phase tensors. The elementary layered corrector used in §3 is Lipschitz, its flux divergence-free including across layer interfaces, which suffices for the same argument. Then send the outer layer period to zero in each macro region. Formula (5) realizes each *finite* intermediate phase partition before these limits are taken. Thus one may choose successively: the outer period to approximate the desired macro tensor, the inner period to approximate the outer pattern by inner laminate tensors, the graph cutoffs to exhaust all final regions, and then the graph fast period. Equivalently the actual successive limits are fastest first. Periodic averaging at each stage also multiplies the indicated phase volume fractions. No differentiation of a discontinuous phase choice or exchange of a degenerating-\(H\) limit with a cell limit is involved. If only one laminate scale is present, omit the other.

**Variable tensors and one diagonal.** For each large integer \(H\), partition \(\Omega\), up to a null set, into its intersections with finitely many open grid cubes of mesh tending to zero. In each nonempty cube choose one value \(B_Q\) of the true smooth field there; eigenframes can be chosen independently for these finitely many constants, with no smooth spectral-frame selection required. Apply the fixed-\(H\) construction patchwise, using the local volumes and tensors in §3, and letting all interface cutoffs (including those adjacent to the original boundary) exhaust their open phases. The piecewise constant macro tensor converges uniformly a.e. to \(B(x)\) by continuity and the uniform \(O(H^{-1})\) estimate, and is uniformly positive definite for all large \(H\). Its volume target converges to \(\int_\Omega\mathfrak c(B(x))\). Its Steklov spectrum converges at every fixed index by direct multiplicative comparison of its quadratic forms with the \(B(x)\) form.

We record how to retain bulk Mosco convergence as the microscale lower bound in (6) deteriorates. At each fixed \(H\), also approximate the Neumann energy resolvent (minimizer of \(E(u)+\|u-g\|_2^2\)) on the first \(H\) members of a fixed countable dense set of \(L^2(\Omega)\). Each fixed-scale-limit step just proved gives strong convergence of these minimizers by fixed-\(H\) coercivity, Rellich and the lower and recovery bounds. Select the scales so that these resolvent outputs and the first \(H\) Steklov values are within \(1/H\) of their macro targets; also require height at most \(1/H\) and normalized volume within \(1/H\). All requirements are finite at each \(H\). The resolvents are contractions, so the resulting resolvent convergence is strong on all \(L^2\). This yields the stated Mosco convergence of the nonnegative closed forms. For clarity, strong convergence of \(R_H=(I+\mathcal L_H)^{-1}\) implies strong convergence of \((\lambda I+\mathcal L_H)^{-1}\) for every \(\lambda>0\) by continuous functional calculus \(t\mapsto t/(1+(\lambda-1)t)\) on \([0,1]\). Write \(E_H(u)+\lambda\|u\|^2\) by its quadratic dual supremum against that resolvent to get the weak liminf, and let \(\lambda\downarrow0\). For the strong recovery, approximate a form-domain element in form norm by elements of the range of the limiting \(R\); for each fixed \(g\), \(R_Hg\to Rg\) and \(E_H(R_Hg)+\|R_Hg\|_2^2=\langle g,R_Hg\rangle\) converge, then diagonalize. This proves (1) and the stated form convergence.

## 5. No smaller volume cost in the bulk-energy sense

Suppose a sequence of graphs over \(\Omega\) satisfies
\[
 \liminf_H H^{-1}\int_\Omega \nabla u\cdot\mathcal A(\nabla f_H)\nabla u
       \ \ge\ \int_\Omega\nabla u\cdot B\nabla u
 \qquad(u\in C_c^\infty(\Omega)).
\tag{7}
\]
Write \(\rho_H=d(\nabla f_H)/H\). If its volume liminf is infinite there is nothing to prove; otherwise pass to a subsequence attaining that liminf with \(\rho_H\,dx\) weakly converging on \(\overline\Omega\) to a finite measure \(\nu\). Pointwise
\[
 H^{-1}\mathcal A(\nabla f_H)\preceq \rho_H I,\qquad
 H^{-1}\operatorname{tr}\mathcal A(\nabla f_H)\le(n-1)\rho_H+H^{-1}.
\tag{8}
\]

For a real cutoff \(\chi\in C_c^\infty(\Omega)\), unit vector \(\xi\), and positive integer \(m\), test (7) with the pair \(\chi\sin(m\,\xi\cdot x)/m\), \(\chi\cos(m\,\xi\cdot x)/m\). The sum of their gradient outer products is exactly \(\chi^2\xi\otimes\xi+m^{-2}\nabla\chi\otimes\nabla\chi\). Sum the lower inequalities, use the first bound in (8) and send \(m\to\infty\) to get \(\int\chi^2\,\xi\cdot B\xi\le\int\chi^2\,d\nu\). Doing this for every vector in a countable dense set on the sphere gives \(\lambda_{\max}(B)\,dx\le\nu\) as measures on \(\Omega\) (compare Radon–Nikodym densities). Next use the finite collection of the same test pairs for \(\xi=e_i,\ i=1,\ldots,n\). Their sum of gradient outer products is \(\chi^2 I+nm^{-2}\nabla\chi\otimes\nabla\chi\). Use the trace bound in (8) on the first term, and the first bound on the \(m^{-2}\) term. This gives \(\operatorname{tr}B/(n-1)\,dx\le\nu\). Inequalities against squared smooth cutoffs imply the measure inequalities by uniform smooth approximation of square roots of nonnegative continuous functions compactly supported in \(\Omega\). Thus the interior absolutely continuous density of \(\nu\) is at least \(\mathfrak c(B)\); boundary mass can only increase the total. This proves the exact lower bound corresponding to (1).
