# The exact upper tail of the true Poisson–Voronoi cell diameter

Let \(D_0\) be the actual diameter of the unit-intensity Poisson–Voronoi typical cell in \(\mathbb R^d\), \(d\ge2\), for the Palm nucleus at 0. Put \(\omega_d=d\kappa_d\), where \(\kappa_d=|B(0,1)|\), and set
\[
 A_d=\frac{\Gamma(d/2)^d}
 {2^{d-1}\sqrt{\pi}(d-1)!\,\Gamma((d+1)/2)^{d-1}},\qquad
 B_d=\frac{2^{d-2}\omega_d^{2d}A_d^2}{\sqrt{d-1}}
                 \left(\frac{\pi}{\omega_d}\right)^{d/2}.
\]
Then, with \(\gamma=d(3d-2)/2\),
\[
                 \Pr(D_0>2r)\sim B_d\,r^\gamma e^{-2\kappa_d r^d}.       \tag{1}
\]
In particular \(B_2=8\pi^2\). In the [companion's simple Poisson and Gumbel limit](chenavier-poisson-voronoi-diameter-sharp-tail-and-gumbel.md), the centering is
\[
 \beta_N=\log N+\frac{3d-2}{2}\log\log N+
               \log\!\left[\frac{B_d}{(2\kappa_d)^{(3d-2)/2}}\right]+o(1).
\]
Thus in the plane \(\pi M_N^2/2-\log N-2\log\log N-\log 2\) has the standard Gumbel limit.

This is the diameter, not the nucleus-centered outradius. The one-end angular factor \(A_d\) is exactly [Calka–d’Errico–Enriquez, Theorem 2, formula (4)](https://arxiv.org/pdf/2511.11189#page=3), with its explicit evaluation in [formula (75)](https://arxiv.org/pdf/2511.11189#page=30); their Theorem 1 is for the centered outradius. The new double-ended calculation is justified by a uniform conditional local argument: pairs sharing defining nuclei and pairs with collapsing exposed cones are not assumed negligible merely because the unconditioned process is in general position.

## 1. A count of well-exposed pairs

Use the notation of the companion: \(s=r^{1-d}\), \(a=r^{-(d-2)/2}\), \(J_r=r^\gamma e^{-2\kappa_d r^d}\); for an ordered pair \(x,y\), use \(m=(x+y)/2\), \(\ell=|x-y|/2\), \(u=(x-y)/|x-y|\). Call a pair of cell points with \(\ell>r\) a witness. For fixed \(M\), let \(N_{M,\eta}\) count **unordered pairs of vertices** which are witnesses in \(0<\ell-r\le Ms,\ |m|\le Ma\), have disjoint defining nonzero nuclei at their two endpoints, and have their spherical normal-cone interiors containing the closed spherical caps of radius \(\eta>0\) about \(u\) at \(x\) and \(-u\) at \(y\). Almost surely each vertex is defined by exactly \(d\) nonzero nuclei.

For fixed \(\eta\) any two distinct counted pairs have projective angle at least \(\eta\): otherwise, exchange endpoints so that the two directions are less than \(\eta\) apart, and both endpoints of the first pair are the unique supporting points in the second pair's directions, forcing equality. Spherical packing bounds \(N_{M,\eta}\) deterministically in terms of \(d,\eta\). The chance of two pairs separated by \(\eta\) is \(o(J_r)\): round their four centers on the companion's \(s\)-mesh and shrink each radius by a fixed multiple of \(s\). In normalized coordinates the prospective two pairs approach two pairs of unit balls tangent at 0, with \(\eta\)-separated axes. Such two unions cannot agree: their disjoint open components determine their unordered centers. Compactness gives a gap above \(2\kappa_d\) in the normalized four-ball union volume. The polynomial number of mesh choices and the uniform gap give the assertion. Consequently
\[
                 \mathbb E N_{M,\eta}-\Pr(N_{M,\eta}\ge1)=o(J_r)
                      \qquad(M,\eta\text{ fixed}).                          \tag{2}
\]

## 2. Uniform recovery of a well-exposed witness

Let \(E_M\) be the event that there is a witness and all witnesses are in the \(M\)-window above. The companion's grid estimate gives
\[
 \Pr(D_0>2r,\ E_M^c)\le(\epsilon_M+o(1))J_r,\qquad \epsilon_M\longrightarrow0.
\]
Every realization of \(E_M\) has an empty deterministic detector: round a witness to an ordered \(s\)-mesh pair \(x_r,y_r\) and require emptiness of
\[
     A_r^-=B(x_r,|x_r|-Ls)\cup B(y_r,|y_r|-Ls)
\]
for a fixed dimensional rounding constant \(L\). The rounded parameters satisfy \(\tau_r=(\ell_r-r)/s\in[-L,M+L]\), \(|m_r|/a\le M+L\) after increasing \(L\) if necessary. Let \(\mathcal D_{r,M}\) be this deterministic list. The sum of its detector probabilities is \(O_M(J_r)\), by the same grid integral (or by the \(O_M(r^\gamma)\) count and \(O_M(e^{-2\kappa_dr^d})\) void bound).

We prove that
\[
 \lim_{\eta\downarrow0}\limsup_{r\to\infty}
 \sup_{\mathcal D_{r,M}}\Pr(E_M,\ N_{M,\eta}=0\mid\Phi(A_r^-)=0)=0.          \tag{3}
\]
Consider any sequence of detectors, rotate their axes to a fixed \(u\), and pass to a subsequence on which \(\tau_r\to\tau\). Outside \(A_r^-\) the nonzero atoms are still Poisson. Near \(x_r\) represent an atom as \(p=x_r+(|x_r|+st)v\), with \(v\in S^{d-1}\) and mark \(t\ge-L\); use the corresponding coordinates at \(y_r\). On any fixed mark window \([-L,T]\) the individual polar intensity relative to surface area \(dS(v)\,dt\) is \(s(|x_r|+st)^{d-1}\to1\), uniformly; likewise for \(y_r\). The two enlarged balls of radii \(|x_r|+Ts,|y_r|+Ts\) overlap in volume at most \(O_{M,T}(r^{(d-1)/2}s^{(d+1)/2})=o(1)\), by the shallow lens bound in the companion. This also bounds the shell regions excluded by the other detector ball, if necessary enlarging \(T\) to \(T\vee L\). Thus the two marked lists converge jointly in total variation on fixed windows to independent Poisson lists of intensity \(dS(v)\,dt\). Under \(w=x_r+s\xi\), the actual Voronoi constraint from \(p\) reads
\[
       (p/r)\cdot\xi\le \frac{(|x_r|+st)^2-|x_r|^2}{2rs},
\]
and converges to \((u+v)\cdot\xi\le t\). At the other endpoint it converges to \((-u+v)\cdot\xi'\le t\). On \(|\xi|\le R\) actual atoms with mark \(t>2R\) cannot constrain membership by the triangle inequality, and the same cutoff works in the limit since \(|u+v|\le2\). Denote the two limiting feasible sets by \(H_+,H_-\).

For either sign write \(e=\pm u\). These local polyhedra have interior almost surely: a sufficiently large shift \(-Te\) strictly satisfies the finitely many constraints with mark \(t\le1\) (no \(v=-e\)); in a small ball about that shift, all \(t>1\) constraints are automatic. Further, choose one finite-mark atom in each angular patch about \(v=\pm e_j\), for an orthonormal basis \(e_j\) of \(u^\perp\). Such atoms almost surely occur in the infinite positive-mark range. Dividing their inequalities by their positive axial coefficients gives transverse slopes near \(\pm e_j\); their convex hull contains \(cB_{u^\perp}\) for a fixed \(c>0\). Hence these finitely many inequalities imply
\[
                         e\cdot \zeta+c|\zeta_\perp|\le C_*                 \tag{4}
\]
for a finite random \(C_*\). With a smaller fixed \(c\) and a larger \(C_*\), the same is true in the coupled actual configuration for all large \(r\). In particular the linear maximum \(S_\pm=\max_{H_\pm}(\pm u)\cdot\zeta\) is attained in a compact upper section. Constraints are locally finite there by the mark cutoff. No \(d+1\) constraints are concurrent, by continuous marks; any \(d\) normals are independent almost surely, and \(e\) is in the span of no \(d-1\) or smaller group, because their transverse projections are absolutely continuous and independent in \(u^\perp\). These claims follow first for finite lists and then by countable union. The linear maximum is therefore at a unique vertex with exactly \(d\) active inequalities and \(e\) in the interior of their positive cone. Each \(S_\pm\) has a diffuse law: condition on the normals of each candidate \(d\)-tuple, whose vertex value is a nonzero linear combination of continuous marks, and use the countable tuple union. In particular \(2\tau+S_++S_-\ne0\) almost surely, by the independence of the two lists. Write \(\zeta_*>0\) for the smaller of the two spherical cone apertures at those maxima, measured about their respective \(e\)'s; its distribution is independent of the detector parameters.

We must also rule out remote witnesses under this conditional law. For every fixed \(\delta>0\), with conditional probability \(1-o(1)\) the cell in \(r^{-1}\)-coordinates is in the \(\delta\)-neighborhood of \([-u,u]\), uniformly over the detector list. Indeed, the segment-containment argument in the companion shows that any additional protecting ball centered at a normalized point outside that neighborhood in a fixed bounded set contributes at least \(c_\delta r^d\) beyond \(A_r^-\), even after rounding its center and shrinking its radius. There are polynomially many mesh centers. For distant points use the finite directional net at a sufficiently large fixed \(Cr\) from the companion; each detector there has volume exceeding \(|A_r^-|+c r^d\), so conditioning still leaves an exponential bound. It follows that all actual witnesses, after a possible endpoint exchange, are at displacement \(o(r)\) from \(x_r,y_r\), in conditional probability. This follows just from their distance exceeding \(2r\) and proximity to the unit segment.

To upgrade this to the microscopic scale, use (4) for any such witness \(x_r+s\xi,y_r+s\xi'\). Put \(P=u\cdot(\xi-\xi')\), \(Q=|\xi_\perp-\xi'_\perp|\). Then \(P+cQ\le2C_*\), and each endpoint's individual forward coordinate is at most \(C_*\). The distance minus \(2\ell_r\), divided by \(s\), is at most \(P+C(s/r)Q^2\): its axial component is \(2\ell_r+sP\asymp r\) on the coarse-localization event. Now \((s/r)Q=o(1)\) there as the coarse error tends to zero, so the upper bound is at most \(P+o(1)(2C_*-P)\). Since the distance exceeds \(2r\) and \(\tau_r\) is bounded, \(P\) is bounded below. Thus each forward coordinate is bounded below, and (4) bounds both transverse coordinates. Both endpoint displacements are tight on scale \(s\), uniformly along the detector sequences.

For clarity, these convergence arguments can all be implemented on a further coupled subsequence: choose increasing finite mark cutoffs tending to infinity so slowly that the probabilities of a mismatch with the common limiting lists are summable, and choose a decreasing coarse tolerance with summable failure on a further subsequence. The conditional marginals are unchanged. Then the preceding microscopic bounds hold eventually with a finite random radius. Any limit of an actual exceeding witness's microscopic endpoints is feasible in \(H_+,H_-\) by the convergence of every fixed constraint. Its distance excess divided by \(s\) has limit \(2\tau+u\cdot(\xi-\xi')\). Hence if \(2\tau+S_++S_-<0\), such witnesses eventually cannot occur. If \(2\tau+S_++S_->0\), the two local maximizing vertices persist in the actual configuration: invert their respective \(d\) active equations, retain the strict slack in the remaining finite list in a compact neighborhood, and ignore farther marks by the cutoff. Their distance exceeds \(2r\) for all large \(r\), their active nonzero atoms in the two shells are disjoint, and the actual normal cones converge locally to the two simplicial normal cones. The connecting direction tends to \(u\); if \(\zeta_*>2\eta\), the actual pair qualifies for the angular test. On \(E_M\) this actual witness is necessarily in the \(M\)-window, so no additional endpoint truncation is needed.

This argument on arbitrary detector sequences bounds the \(\limsup\) of the conditional probabilities in (3), for fixed \(\eta\), by \(\Pr(\zeta_*\le2\eta)\): take a sequence approaching the supremum and the just-described subsequences. Sending \(\eta\downarrow0\) proves (3). Multiplying by the sum of detector probabilities shows that \(\Pr(E_M,N_{M,\eta}=0)/J_r\) tends to zero in the same iterated limits. Together with (2) and the complementary saddle-window bound, this reduces (1) to the iterated first moment of \(N_{M,\eta}\).

## 3. Anchored change of variables and the constant

For each ordered list of \(d\) active nonzero nuclei at \(x\), write \(p_i=x+|x|v_i\), \(v_i\in S^{d-1}\), \(e_x=x/|x|\). This is one-to-one off the null set of dependent nucleus vectors: \(2p_i\cdot x=|p_i|^2\) determines the center. In a tangent frame for each \(v_i\), the \((d-1)\) angular columns in its own block give \(|x|^{d-1}\). The remaining normal row of the derivative in that block is \(e_x+v_i\), because \(v_i\cdot d(x+|x|v_i)=(v_i+e_x)\cdot dx\) at fixed angle. Thus the Jacobian is
\[
       |x|^{d(d-1)}|\det(v_i+e_x)_{i=1}^d|
         =|x|^{d(d-1)}d!\,\Delta_d(-e_x,v_1,\ldots,v_d).
\]
Use the independent change at \(y\). Mecke's formula for the disjoint lists has coefficient \(1/[2(d!)^2]\), removing the list orders and the endpoint order. Both \(d!\)'s cancel, leaving \(1/2\). The remaining conditions are that each inserted list misses the other open ball, that the two angular tests hold, and that the protecting union is empty of the other points. The void factor is \(e^{-V_0(x,y)}\).

Write \(\ell=r+s\tau,\ m=az\). On the bounded window, the Hessian of \(|\cdot|^d\) and the vanishing lens estimate give uniformly, with \(z_\parallel=z\cdot u\),
\[
 V_0(x,y)=2\kappa_d r^d+
           2\omega_d\tau+\omega_d\bigl(|z_\perp|^2+(d-1)z_\parallel^2\bigr)+o(1).
\]
The cross-list avoidance tends to one for almost every angular tuple: a limiting \(x\)-list atom is \(u+v\), and its distance from the opposite center \(-u\) is \(|2u+v|>1\) unless \(v=-u\). The other list is analogous. Let \(A_d(\eta)\) be the endpoint angular integral relative to uniform probability on the sphere, with integrand \(\Delta_d(-u,v_1,\ldots,v_d)\) and the cap-in-interior test for the cone generated by \(u+v_i\). Take \(\eta\downarrow0\) through continuity points of the limiting aperture law in the angular integral. The basis matrices are nondegenerate almost everywhere and their cones vary continuously away from boundary tests, so bounded convergence for fixed \(M,\eta\) gives the product \(A_d(\eta)^2\); the negative endpoint is its reflected copy. Restoring surface area contributes \(\omega_d^{2d}\).

At \(\eta\downarrow0\) the test becomes \(u\in\operatorname{int}\operatorname{pos}(u+v_1,\dots,u+v_d)\), **not** absence of an angular restriction. Every longitudinal coefficient \(1+u\cdot v_i\) is positive almost surely; taking transverse parts shows the test is equivalent to the origin being in the interior of the convex hull of the transverse projections of the \(v_i\). Indeed, positive weights cancel the projections exactly when the corresponding positive combination of normals is along \(u\), and a generic basis has interior cone precisely for all-positive coefficients. The boundary has probability zero by the diffuse transverse projections. This is the CDE angular integral with fixed host angle \(-u\) (rotational invariance permits fixing that angle, whose orthogonal plane is \(u^\perp\)). Hence \(A_d(\eta)\uparrow A_d\).

Finally \(dx\,dy=2^d\,dm\,\ell^{d-1}d\ell\,dS(u)\); the radial measure \(\ell^{d-1}d\ell\sim d\tau\), and the midpoint measure contributes \(a^d\). The product radial powers \((|x||y|)^{d(d-1)}a^d\sim r^\gamma\). With the \(1/2\) from the unordered pair, integration over \(u\) gives \(2^{d-1}\omega_d\), the radial exponential integral as \(M\to\infty\) gives \(1/(2\omega_d)\), and the midpoint Gaussian integral gives \((\pi/\omega_d)^{d/2}/\sqrt{d-1}\). Thus the iterated first moment divided by \(J_r\) is exactly \(B_d\) in (1). The centering formula follows by solving \(N\Pr(D_0>2r)=1\) at this equivalent and using the companion's Gumbel limit.
