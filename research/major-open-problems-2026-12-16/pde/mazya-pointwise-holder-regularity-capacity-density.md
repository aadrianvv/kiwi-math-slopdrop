# A fixed-center capacity characterization of Hölder regularity for elliptic Dirichlet data

Research manuscript. Independently checked internally; not externally refereed.

**Theorem.** Let \(\Omega\subset\mathbb R^n\), \(n\ge2\), be a bounded domain, let \(0\in\partial\Omega\), and let \(L=-\operatorname{div}(A\nabla)\) have real bounded measurable symmetric uniformly elliptic coefficients. Write \(u_\varphi\) for the elliptic-measure solution, and \(F_r=\overline B_r\setminus\Omega\). The following are equivalent.

1. For some \(\alpha>0\), every bounded Borel \(\varphi\) with \(|\varphi(y)-\varphi(0)|\le C_\varphi|y|^\alpha\) has \(|u_\varphi(x)-\varphi(0)|\le C'_\varphi|x|^\alpha\).
2. For some \(\lambda>0,C<\infty\), \(\omega_L^x(\partial\Omega\setminus B_r)\le C(|x|/r)^\lambda\) for all \(x\in\Omega\cap B_r\) and \(r>0\).
3. The single-center condenser capacity density is positive:
\[
 \inf_{0<r<r_0}\frac{\operatorname{cap}_2(F_r;B_{2r})}{r^{n-2}}>0 \qquad\text{for some }r_0>0.
\tag{1}
\]
Here relative capacity is the infimum of \(\int_{B_{2r}}|\nabla v|^2\) over \(v\in W^{1,2}_0(B_{2r})\) with quasi-continuous representative at least 1 quasi-everywhere on \(F_r\). In dimension two the denominator in (1) is 1. No capacity density at any other center is required.

This affirmatively answers Maz'ya's [2018 Problem 23, §5.2, pp. 13–15](https://link.springer.com/content/pdf/10.1007/s00020-018-2460-8.pdf#page=14), asking whether Hölder regularity at a boundary point is operator independent. The exact same-exponent condition and equivalent relative, all-scales tail are stated in his [2014 paper, Definitions 1–2 and Corollary 1](https://users.mai.liu.se/vlama82/pdf/Notes1.pdf#page=2); that paper explicitly assumes Wiener regularity. The 2018 version states the equivalent tail (5.2). The theorem does **not** say that a prescribed fixed exponent is operator independent. §4 also treats the literal continuity-only reading if the solution's limit is not required to equal the datum at an irregular point.

Closest prior: [Aikawa, 2002, Theorem 1](https://www.cambridge.org/core/journals/bulletin-of-the-london-mathematical-society/article/abs/holder-continuity-of-the-dirichlet-solution-for-a-general-domain/34D35BC1C38E05C4A9389B4507B28E14) treats global Hölder preservation for the Laplacian. [Cao–Hidalgo-Palencia–Martell–Prisuelos-Arribas–Zhao, Thm. 1.10 and §5.1](https://arxiv.org/pdf/2311.03270#page=6) prove the global analogue for rough elliptic operators in ambient dimension at least three. Their passage from global to local measure decay uses the global decay hypothesis again at a different boundary center \(x_*\) in (5.29), not just at the given point; their Step 5 uses the classical relative potential comparison once local escape has been controlled. Below, a subharmonic Green gauge replaces the moved-center argument and works also in the plane. Capacity density sufficiency and the scalar elliptic potential theory are classical. This is a fixed-center result, not a new proof claim for the cited global results. The cited papers and targeted exact-title, numbered-problem and repository searches located no exact equivalent for the fixed-center rough-operator statement. The 1984 source cited for counterexamples to the weaker averaged Wiener condition, LNM 1043 pp. 509–510, was not independently accessible in this pass. Neither a fixed-outer-radius decay bound nor preservation of an exponent with loss is the relative estimate in (2); they are not used as substitutes for it below.

## 1. Standard inputs and a Green gauge at one center

Extend \(A\) outside \(\Omega\) by the identity; choose \(R\) with \(\overline\Omega\subset B_{R/4}\). Use the ball Dirichlet Green function of \(L\), positive, symmetric, continuous off its pole and zero on the boundary. The following classical inputs are used: scalar interior Harnack (hence oscillation contraction on concentric balls), existence and symmetry of the Green function, representation of relative capacitary potentials by their capacitary measures, and the bounded harmonic comparison principle with a capacity-zero exceptional boundary set. See [Littman–Stampacchia–Weinberger, §§2, 4, 6–8](https://numdam.org/item/ASNSP_1963_3_17_1-2_43_0.pdf); in particular Thm. (2.2) for Harnack and Thm. (6.4) for relative potentials. We use the ordinary Perron interpretation: continuous data are attained at every Wiener-regular point, the irregular set is polar, and bounded comparison is valid ignoring polar exceptional points. The Euclidean and \(A\)-energy relative capacities are comparable by ellipticity. Relative potentials \(U\) equal 1 quasi-everywhere on the obstacle, are in \(W^{1,2}_0\) of the ball, and are harmonic off the obstacle; the capacitary measure has total mass equal to the \(A\)-energy capacity. These are also the potential-theory inputs used in [Cao et al., §5, Lemma 5.12](https://arxiv.org/pdf/2311.03270#page=26).

Here are the only Green size estimates needed. For a ball centered at \(z\), let \(b(x)=G_{B_{2r}(z)}(x,z)\). If \(\sigma\) is the \(A\)-capacitary measure of \(\overline B_r(z)\) in \(B_{2r}(z)\), then its support lies on \(\partial B_r(z)\) and its mass is comparable to \(r^{n-2}\). By symmetry and capacitary representation, \(1=\int b\,d\sigma\) (evaluate the potential at \(z\)). The Harnack chain on \(\partial B_r(z)\) has uniformly bounded length in the scaled annulus avoiding the pole. Consequently
\[
 b(x)\asymp r^{2-n}\qquad (|x-z|=r)
\tag{2}
\]
uniformly in \(r,z,A\) with the ellipticity fixed. This argument includes \(n=2\) with constants at each comparable scale. For nested balls the difference of their Green functions with the same pole is harmonic in the smaller ball with boundary values from the larger one; this is the Green decomposition by harmonic extension of these boundary values (or the Dirichlet resolvent with the canceled point source).

Put \(g=G_{B_R}(\cdot,0)\), \(m(r)=\inf_{\partial B_r}g\), \(M(r)=\sup_{\partial B_r}g\). In \(B_{2r}\), \(g=b+h\), where \(h\) is harmonic with boundary values \(g|_{\partial B_{2r}}\). The maximum principle and (2) give
\[
 m(r)\ge m(2r)+c r^{2-n},\quad M(r)\le M(2r)+C r^{2-n}.
\tag{3}
\]
Harnack oscillation contraction for \(h\) on \(B_r\) improves the oscillation bound to
\[
 M(r)-m(r)\le C r^{2-n}+\theta[M(2r)-m(2r)],\qquad \theta<1.
\tag{4}
\]
For instance apply Harnack to \(h-m(2r)\); the infimum on \(\overline B_r\) is at least a fixed fraction of the supremum since \(\overline B_r\subset B_{2r}\), implying contraction of oscillation. Work first along \(r_j=2^{-j}R/4\); intermediate radii are bounded by the two bordering spheres by the harmonic maximum/minimum principle on that annulus. Equations (3) show \(g(x)\asymp |x|^{2-n}\) for \(n\ge3\) and \(|x|\le R/4\) (enlarge fixed-scale constants). For \(n=2\), (4) makes the dyadic circle oscillations uniformly bounded. Summing (3) between spheres, using those oscillation bounds to interchange max and min at the endpoints, and using the bordering circles for non-dyadic radii proves
\[
 c\log\frac{|y|}{|x|}-C
 \le g(x)-g(y)\le C\log\frac{|y|}{|x|}+C,
 \qquad 0<|x|\le |y|\le R/4.
\tag{5}
\]
In particular \(g\to\infty\) at the pole. The same argument is valid in balls centered at any pole.

For \(a>0\) let \(w(x)=(1+g(x))^{-a}\) if \(n\ge3\), and \(w(x)=e^{-ag(x)}\) if \(n=2\); define \(w(0)=0\). The function is continuous on \(\overline\Omega\), strictly positive off \(0\), and \(L\)-subharmonic in \(\Omega\), since each scalar composition is convex and the chain rule holds locally away from the pole. By (5) or the power bounds, there are \(\gamma,\Gamma>0\), independent of \(a\), and a finite \(C_a\) such that
\[
 C_a^{-1}(|x|/|y|)^{a\Gamma}\le w(x)/w(y)\le C_a(|x|/|y|)^{a\gamma}
 \qquad (0<|x|\le |y|\le R/4).
\tag{6}
\]
In \(n\ge3\) take \(\gamma=\Gamma=n-2\). The directional comparison at equal radii is included.

## 2. Necessity of centered capacity density

Condition 1 implies 2 by applying it to \(\varphi(y)=|y|^\alpha\): \(u_\varphi(x)\ge r^\alpha\omega_L^x(\partial\Omega\setminus B_r)\). Conversely condition 2 gives condition 1 with any \(0<\alpha<\lambda\), by splitting the boundary into \(B_{2|x|}\) and shells \(2^j|x|\le |y|<2^{j+1}|x|\) and summing the resulting geometric series. This familiar argument also shows that there is no need to preserve the endpoint \(\lambda\).

Assume 2, and choose \(a>0\) so that \(a\Gamma<\lambda\) in (6). Let \(v\) be the harmonic extension of the boundary values of \(w\). On boundary points with \(|y|\le2|x|\), (6) gives \(w(y)\le Cw(x)\). On each shell of index \(j\ge1\), (6) gives \(w(y)\le C 2^{(j+1)a\Gamma} w(x)\) and condition 2 bounds the shell mass by \(C 2^{-j\lambda}\). Thus \(v\le C_1 w\). The reverse bound \(v\ge w\) is the subharmonic comparison for continuous data \(w\). In particular
\[
 w\le v\le C_1w \quad\text{in }\Omega.
\tag{7}
\]

Fix a small \(r>0\) and take the relative \(A\)-potential \(U\) of \(F_{r/2}\) in \(B_r\). All points of \(\partial B_{r/2}\cap\Omega\) have \(v\ge c\,w(r e_1)\) by (6)–(7). The bounded function \(1-U\) is harmonic in \(\Omega\cap B_{r/2}\) and tends to zero at quasi-every boundary point there lying in \(F_{r/2}\) (Kellogg for the local condenser). On the rest of that domain's boundary \(1-U\le1\). Since \(v\ge0\), boundary comparison gives
\[
 v\ge c\,w(r e_1)(1-U)\quad\text{in }\Omega\cap B_{r/2}.
\tag{8}
\]
Choose a fixed \(\varepsilon\in(0,1/2)\) so small that \(C_1C_a\varepsilon^{a\gamma}<c/2\). By (6)–(8), \(U\ge1/2\) on \(\Omega\cap B_{\varepsilon r}\); the remaining points of \(B_{\varepsilon r}\) are in \(F_{r/2}\), where \(U=1\) quasi-everywhere. Poincaré on \(B_r\) therefore gives
\[
 \operatorname{cap}_{A}(F_{r/2};B_r)
 =\int_{B_r}A\nabla U\cdot\nabla U
 \ge c' r^{-2}\int_{B_r} U^2
 \ge c''\varepsilon^n r^{n-2}.
\]
This proves (1), including the relative-condenser planar case. No pointwise lower bound for escape from the *global* domain has been assumed in dimension two, where a whole-space equilibrium kernel would not give one.

## 3. Sufficiency at the same single center

Assume (1) and denote by \(U_s\) the \(A\)-potential of \(F_s\) in \(B_{8s}\). Its mass is bounded below by \(c s^{n-2}\). Indeed, relative capacities with outer balls \(B_{2s}\) and \(B_{8s}\) are comparable for compact subsets of \(B_s\): to see the nontrivial direction multiply a trial function for the larger ball by a cutoff supported in \(B_{2s}\), equal to one on \(\overline B_s\), with gradient \(O(1/s)\), and apply Poincaré in \(B_{8s}\).

For \(x,y\in B_s,\ x\ne y\), \(G_{B_{8s}}(x,y)\ge c s^{2-n}\). To verify it, use the Green function in \(B_{4s}(y)\subset B_{8s}\), apply (2) on \(\partial B_{2s}(y)\), and then the minimum principle inside, with the divergence at the pole proved above (alternatively use the nested dyadic minimum bounds). Domain monotonicity then proves the stated bound. Capacitary representation gives \(U_s(x)\ge c_0>0\) for \(x\in\Omega\cap B_s\), uniformly in all small \(s\).

For fixed \(r\) choose a continuous boundary cutoff equal to zero on \(\overline B_{r/2}\) and one outside \(B_r\), valued in \([0,1]\), and let \(f\) be its harmonic extension. It dominates \(\omega_L^x(\partial\Omega\setminus B_r)\). For \(8s\le r/2\) small, set \(M=\sup_{\Omega\cap B_{8s}}f\) and compare \(f\) to \(M(1-U_s)\) there. On the sphere \(\partial B_{8s}\), the potential is zero; on \(\partial\Omega\) inside the ball, \(f\) tends to zero except at its polar irregular set and \(1-U_s\) is nonnegative. The comparison is therefore valid, and \(\sup_{\Omega\cap B_s}f\le(1-c_0)M\). Iterate on radii reduced by 8; this yields condition 2. The initial radius can be \(\min(r/2,r_0)\); for \(r\) between \(2r_0\) and \(\operatorname{diam}\Omega\) absorb the bounded ratio in the constant. For larger \(r\) the tail is zero. This completes the equivalence.

## 4. If the limit is allowed to differ from the boundary datum

Suppose one reads the 2018 preliminary definition merely as asking that \(u_\varphi\) have an \(\alpha\)-Hölder limit at \(0\), without requiring equality to \(\varphi(0)\). This version is still operator independent, with the following exact additional case: the complement is locally polar.

In fact, Wiener-regular boundary points are independent of \(A\) by the classical Wiener theorem. If distinct regular boundary points \(y_j\to0\) exist, apply the hypothesized weaker property to the continuous datum \(|y|^\alpha\). Choosing \(x_j\in\Omega\) close to \(y_j\) with \(u_\varphi(x_j)-\varphi(y_j)\to0\) shows that its limit must be zero. This single datum proves condition 2 as in §2.

Otherwise all boundary points sufficiently near \(0\), with the possible exception of \(0\) itself, are Wiener-irregular. The local boundary is then polar by Kellogg and the zero capacity of a point. In a small ball, remove that polar boundary with \(W^{1,2}\) cutoffs tending to one in \(W^{1,2}\); on its complement \(1_\Omega\) is locally constant, and testing its distributional derivatives with these cutoffs gives zero. Since the ball is connected and contains points in the open set \(\Omega\), \(1_\Omega=1\) a.e. there, and hence the complement has no interior there. It equals the local boundary, so is polar. Every bounded local weak \(L\)-solution then extends through this polar set: multiply a fixed test by cutoff functions vanishing near the set, first use Caccioppoli with the same cutoffs to get finite local gradient energy, and pass to the limit by Cauchy–Schwarz and the vanishing cutoff energies. Interior De Giorgi–Nash gives a fixed positive Hölder exponent for every bounded solution, regardless of the datum. This extra case has no bearing on (5.2), and the trace-attaining version does not include it.
