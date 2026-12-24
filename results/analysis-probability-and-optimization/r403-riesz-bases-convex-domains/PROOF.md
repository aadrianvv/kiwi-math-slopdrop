# Exponential Riesz bases on convex domains: polytopality, symmetry and planar classification

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r403.md). This internal review is not peer review. The ranked result also has a [separate Lean formalization](../../../formalization/R403-LEAN-SCOPE.md).

Research draft.

**Theorem.** Let $K\subset\mathbb R^d$ be a convex body, $d\ge2$. If $L^2(K)$ has a Riesz basis of real-frequency exponentials, then $K$ is a centrally symmetric polytope. In the plane there is an exact characterization:
$$
 L^2(K)\ \text{has an exponential Riesz basis}
 \quad\Longleftrightarrow\quad
 K\ \text{is a centrally symmetric polygon}.
$$

Here the functions are $e^{2\pi i\lambda\cdot x}$ for $\lambda$ in a countable subset of $\mathbb R^d$; their synthesis operator must be a bounded isomorphism from $\ell^2$ onto $L^2(K)$. We use Lebesgue measure; equivalently work with the interior $\Omega$, as the boundary is null.

The planar **sufficiency** is the theorem of [Debernardi and Lev](https://arxiv.org/abs/1907.04561), who more generally give existence on zonotopes. For **necessity** our key input is [Ortega-Cerdà, arXiv:2609.18426v2](https://arxiv.org/pdf/2609.18426v2), especially his stationary projection construction and estimate (5.13). That paper excludes balls, smooth convex domains with $C^2$ boundary and triangles; see also its Remarks 6.4 and 7.2 concerning the geometry of boundary crossings. [Wan, arXiv:2609.16674, Theorem 1.1](https://arxiv.org/pdf/2609.16674#page=2) independently excludes balls and, among other sets, convex polytopes with an unpaired facet. We use a two-order boundary limit, valid even with infinitely many flat patches and no smooth open patch, and a tangential trace argument to force *equal areas* rather than just pairing of opposite facets. The first step is independent of the second.

This concerns neither orthogonal bases (for which [Lev and Matolcsi](https://arxiv.org/abs/1904.12262) established the convex-body case of Fuglede's conjecture) nor merely complete minimal systems (Ortega-Cerdà, Theorem 9.1). No converse in higher dimensions is asserted here.

## 1. Stationary comparison

We detail precisely the consequences used from Ortega-Cerdà, §§2–5, where the construction applies to a bounded open domain with null boundary. Under the basis hypothesis there are a compact metrizable probability space $(X,\mu)$ with a continuous measure-preserving $\mathbb R^d$-action $\tau_y$, and a strongly continuous unitary representation
$$
 H=L^2(X,\mu),\quad U_y f=f\circ\tau_y
   =\int e^{2\pi i y\cdot\theta}\,dE(\theta) f .
$$
Here $\tau_y\Gamma=\Gamma+y$ in his (3.4); $E$ is the joint spectral measure, by the spectral theorem for commuting unitary groups. In particular $E(\{0\})\mathbf 1=\mathbf 1$, with $\mathbf 1$ the constant unit vector. There are norm-continuous orthogonal projections $M_t$ on $H$ given by
$$
 M_t f=\int_{\mathbb R^d} e^{2\pi i t\cdot y} B_y U_y f\,dy,
 \tag{1}
$$
where $B_y$ is multiplication by a bounded function on $X$, continuous in $y$ in operator norm with compact support in $y$. Most importantly, for one $\gamma<1$,
$$
 P_t=E(\Omega-t),\qquad \|P_t-M_t\|\le\gamma
 \quad (t\in G),
 \tag{2}
$$
where $G\subset\mathbb R^d$ is a conull Borel set. Indeed (1) is (5.6) of that paper, and (2) is Proposition 5.2. To identify its cutoff in spectral notation, the approximants (4.10) are the bounded multipliers $m_R(t+\theta)$ converging to $1_\Omega(t+\theta)$ off the translated boundary, which is spectral-null at good parameters by Proposition 4.1. A finite scalar control measure $\sigma$ having exactly the $E$-null sets is obtained by summing spectral measures of a dense sequence of unit vectors with summable strictly positive weights.

Bounded pointwise $\sigma$-a.e. convergence of symbols implies strong convergence by the spectral theorem. Estimates (2) pass to strong limits with $M_t$ evaluated at the limiting parameter. Two such limiting orthogonal projections at the same parameter cannot be strictly nested: if $\|P-M\|\le\gamma<1$, then $M:\mathrm{Ran}\,P\to\mathrm{Ran}\,M$ is an isomorphism, since it and its adjoint are bounded below by $\sqrt{1-\gamma^2}$. It cannot be both injective on a larger space and surjective on a strictly smaller subspace.

## 2. Nonpolytopes: commute two limits only on feasible rays

We use the characterization of compact convex polytopes by closed radial cones [Shapiro–Nemirovski, *Duality of linear conic problems*, Lemma 1](https://optimization-online.org/wp-content/uploads/2003/12/793.pdf#page=4). If $K$ is not a polytope, some $p\in K$ and $e\in\mathbb R^d$ satisfy
$$
 e\in\overline{T}\setminus T,\qquad T=\mathrm{cone}(K-p).
$$
In particular $p+te\notin K$ for every $t>0$.

Choose $n$ with $p+n\in\Omega$, such that $p+t(e+r n)\in G$ for almost every pair $t,r>0$. Indeed for each fixed positive pair the map from $n$ to this parameter is an invertible affine map, so Fubini gives the choice. Also $e+r n\in\mathrm{int}\,T$ for every $r>0$: if $e_j\to e$ in $T$, then $e-e_j+r n\in\mathrm{int}\,T$ for large $j$. Hence $p+t(e+r n)\in\Omega$ for all sufficiently small positive $t$ at fixed $r$. For example, $e-e_j+r n$ belongs to $r(\Omega-p)$ for large $j$, and a nonnegative combination of directions from $K-p$ with positive weight on an interior point enters $\Omega$ at short times.

For $q=p+\theta$ put
$$
 J_q(t,r)=1_\Omega(q+t(e+r n)),\quad
 A(\theta)=\lim_{t\downarrow0}\lim_{r\downarrow0}J_q(t,r),\quad
 D(\theta)=\lim_{r\downarrow0}\lim_{t\downarrow0}J_q(t,r).
$$
Both iterated limits exist **for every** $\theta$, and $A\le D$. Here are the details.

* At fixed $t$ the inner limit for $A$ is one exactly when $q+te\in K$ and $q+te+u n\in\Omega$ for some $u>0$. This uses the interval property and convexity between a point of $K$ and an interior point. These two conditions together select an interval of $t>0$ by convexity, possibly empty. Thus the outer limit exists.
* At fixed $r$ the inner limit for $D$ is one exactly when $q\in K$ and some $q+t(e+r n)$ is in $\Omega$ for $t>0$. For $q\in K$, the feasible slopes $r$ form an interval: $e+r n$ must lie in the convex cone of positive multiples of $\Omega-q$. Hence this outer limit also exists.
* If $A=1$, closedness gives $q\in K$. Pick one admissible $t>0$ in the first bullet. Then $q+t(e+r n)\in\Omega$ for all sufficiently small $r>0$. The second bullet gives $D=1$.

At $\theta=0$, however, $A(0)=0$ and $D(0)=1$ by the choice of $e,n$. These iterated limits can be taken in (2) without any exceptional-parameter assumption at the endpoints. Indeed at almost every fixed $t>0$ let $r$ decrease to zero along a sequence of good pairs, using strong convergence to get the inner-limit estimate against $M_{p+te}$. Then decrease $t$ to zero along such $t$'s. In the other order, for almost every fixed $r$ first use good $t$'s decreasing to zero, getting the inner-limit estimate against $M_p$, and then let $r$ decrease to zero. All symbols are Borel, for instance by taking the pointwise limits along numerical sequences. Thus both $A(E)$ and $D(E)$ are within $\gamma$ of $M_p$, whereas their ranges are strictly nested by the constant vector. This contradicts §1 and proves polytopality.

## 3. Exchange across parallel supporting planes

Assume now that $K$ is a polytope, with a chosen facet in the supporting plane through $p$, inward unit normal $\eta$, tangent space $L=\eta^\perp$, and width $a>0$ in this direction. Write the two relatively open facets parallel to $L$ as
$$
 p+F,\quad p+a\eta+F',\qquad F,F'\subset L,
$$
taking $F'=\varnothing$ if the opposite support face has smaller dimension. We prove $|F|=|F'|$ in $(d-1)$-dimensional Lebesgue measure.

For almost every $s\in L$, $t=p+s$, the projections
$$
 C_s=E(\Omega-t),\quad A_s=E(F-s),\quad D_s=E(a\eta+F'-s)
$$
are pairwise orthogonal, and
$$
 P_s^+=C_s+A_s,\qquad P_s^-=C_s+D_s,\qquad
 \|P_s^\pm-M_{p+s}\|\le\gamma .
 \tag{3}
$$
In fact, apart from the two relative interiors displayed above, all boundary points lie in a finite union of affine hyperplanes not parallel to $L$. Thus for each $\theta$ this remaining boundary is met by $p+s+\theta$ on a Lebesgue-null set of $s$; Fubini with $\sigma$ applies. For almost every $s$, approach $p+s$ from either side by good parameters $p+s+h\eta$ as $h\to0^\pm$, possible by Fubini with ambient Lebesgue measure. The cutoff symbols then converge $\sigma$-a.e. to the stated ones. This explains why (3) holds along the *whole plane*, not just over the facet.

Use the same letters without subscripts for the corresponding decomposable operators on
$\mathcal K=L^2(L_s;H)$, including $M$ with fibers $M_{p+s}$. These fields are measurable by joint Borel functional calculus and separability, and (3) holds in operator norm on $\mathcal K$. There is a decomposable partial isometry $V$ satisfying
$$
 V^*V=A,\qquad VV^*=D
 \tag{4}
$$
and commuting with every operator commuting with $M,P^\pm,A,D$. Indeed
$$
 T=P^- M(MP^-M+I-M)^{-1}M P^+
$$
restricts to the isomorphism $(M|_{\mathrm{Ran}\,P^-})^{-1}M|_{\mathrm{Ran}\,P^+}$, by §1. It fixes $\mathrm{Ran}\,C$ pointwise, so the quotient isomorphism is represented by $DTA:\mathrm{Ran}\,A\to\mathrm{Ran}\,D$ in the orthogonal complements. Take its polar partial isometry, zero on $A^\perp$ (meaning $\ker A$). The formulas and functional calculus give both the decomposability and commutations claimed.

## 4. Tangential covariance

Denote by $H_\lambda\subset H$ the normal eigenspace
$$
 U_{h\eta} f=e^{2\pi i h\lambda} f\quad(h\in\mathbb R).
$$
Equivalently it is the spectral subspace $\theta\cdot\eta=\lambda$. Write $\mathcal I$ for the normal-invariant sigma algebra (modulo null sets), so $H_0=L^2(X,\mathcal I,\mu)$. It is preserved by every tangent translation. In particular $A$ is supported on $L^2(L_s;H_0)$ and $D$ on $L^2(L_s;H_a)$.

Fourier transform in $s$ to $x\in L$ with kernel $e^{-2\pi i s\cdot x}$. For each $b\in L^\infty(X,\mathcal I,\mu)$ form the multiplication operator in these coordinates
$$
 (R_b \psi)(x,\omega)= b(\tau_x\omega)\psi(x,\omega).
$$
All of $M,P^\pm,A,D$ commute with these multipliers in the transformed representation. Indeed
$$
 \psi_s\longmapsto e^{2\pi i s\cdot y}U_y\psi_s
$$
becomes $\psi(x,\omega)\mapsto\psi(x-y_L,\tau_y\omega)$, where $y_L$ is the tangential component of $y$. This commutes with $R_b$ by normal invariance and Fubini. The joint Borel spectral calculus of these twisted translations consists of multipliers by bounded Borel functions of $s+\theta$, giving the assertion for each spectral cutoff used in §3. For $M$, apply (1), since each $B_y$ is also a multiplier in the $(x,\omega)$ coordinates. Consequently $V$ has the same commutations.

There is a bounded $u\in H_a$ with $|u|\in\{0,1\}$ a.e. such that $H_a=u H_0$. Indeed choose a countable dense sequence in $H_a$ and on the support of the first nonzero value at each point take its phase, putting zero where there is none. Absolute values and the partition are normal-invariant, so $u\in H_a$. Every $f\in H_a$ vanishes a.e. outside this union, and $\bar u f\in H_0$, proving the assertion. This also handles $H_a=0$ and requires no ergodicity.

On $L^2(L_s;H_0)$ take
$$
 W=\bar u V|_{L^2(L_s;H_0)}
$$
where $u,\bar u$ denote multiplication. This is a decomposable partial isometry with initial and final projections $A$ and $\bar u D u$ restricted to this space: multiplication by $\bar u$ is isometric on $H_a$. Its Fourier conjugate still commutes with every $R_b$ there.

## 5. An elementary trace identity

For any bounded decomposable $W=(W_s)$ on $L^2(L_s;H_0)$ whose Fourier conjugate $\widetilde W$ commutes with the $R_b$ above,
$$
 \int_L \|W_s\mathbf1\|^2\,ds
 =
 \int_L \|W_s^*\mathbf1\|^2\,ds
 \tag{5}
$$
if the left side is finite. We include the argument to account for the possibly infinite-dimensional normal eigenspaces.

Let $k(x,\omega)$ be the $L^2$ Fourier transform of $W_s\mathbf1$, and set
$$
 k^\sharp(v,\omega)=\overline{k(-v,\tau_v\omega)}.
$$
These have equal $L^2$ norm by invariance, and both take values in $H_0$ as functions of the second variable. For scalar $\phi\in C_c^\infty(L)$, Fourier transformation and the commutation give
$$
 \widetilde W(R_b(\phi\mathbf1))(x,\omega)
 = b(\tau_x\omega)\int_L k(x-y,\omega)\phi(y)\,dy .
$$
Pair with $\psi(x)\mathbf1$ for scalar $\psi\in C_c^\infty(L)$. In the integral change $\omega$ to $\tau_{y-x}\omega'$ so that the multiplier becomes $b(\tau_y\omega')$. This proves
$$
 \widetilde W^*(\psi\mathbf1)(y,\omega')
   =\int_L k^\sharp(y-x,\omega')\psi(x)\,dx .
$$
Indeed all these pairings are absolutely integrable by compact support and Cauchy–Schwarz; the right side is $L^2$ by convolution with an $L^1$ function. The tested $R_b(\phi\mathbf1)$ span a dense subspace since they are the images of a dense tensor span under the unitary $\xi(x,\omega)\mapsto\xi(x,\tau_x\omega)$, with inverse using $-x$. These changes of variables on the original probability space preserve the normal-invariant sections since the actions commute. Returning by inverse Fourier transform gives
$$
 \check\psi(s)\,W_s^*\mathbf1
  =\check\psi(s)\,\mathcal F^{-1}k^\sharp(s).
$$
One can use a countable family of modulations of a test function of nonzero integral so that some $\check\psi$ is nonzero at each $s$. Plancherel now gives (5).

## 6. Area balance

Apply (5) to §4. By (4), the atom at zero and Fubini,
$$
 \begin{aligned}
 |F|&=\int_L \langle A_s\mathbf1,\mathbf1\rangle\,ds
       =\int_L \|W_s\mathbf1\|^2\,ds\\
 &=\int_L\|W_s^*\mathbf1\|^2\,ds
       =\int_L \langle D_s u,u\rangle\,ds
       =|F'|\,\|u\|^2\le |F'|.
 \end{aligned}
$$
In the last equality the spectral measure of $u$ is supported on $\theta\cdot\eta=a$, and for each such frequency the set of $s$ with $\theta\in a\eta+F'-s$ has measure $|F'|$. Thus the opposite facet exists, and repeating from that side proves equality of areas.

It follows that the surface area measures of $K$ and $-K$ agree. Minkowski's uniqueness theorem gives equality up to translation, as required. In the plane the cited sufficiency now finishes the characterization. $\square$

## Reviewed companion from the December campaign

# K1615 — PASS, upgrade R403 (sufficiency construction only) Audited source paths: shared-axis/riesz-flow-all-axes.md; shared-axis/riesz-flow-multitile.md; shared-axis/riesz-sparse-real.md. No claim unrestricted convex sufficiency. Other historical companions not necessary for this theorem, do not auto-import as reviewed. For interval-fiber bounded A which lattice multitiles with multiplicity m, and Q with positive interval fibers over D, shared-axis Minkowski fiber sum has an exponential Riesz basis if X (Jordan measurable), D, Q have real-frequency Riesz bases. All axis orientations are covered, without new conditions on bounded measurable endpoints. The sparse insertion independently checked uses separated clusters, Jordan approximation, polynomial inverse Gram localization, and a two-pass choice of bandwidth. In the flow proof local finite m-fold covering produces ordered exchanges. Each active character matrix is uniformly invertible by its Vandermonde determinant and bounded differences; relation columns triangularly identify the kernel of folded base analysis with L²(X×Q). Equations (1)–(3) give exact partial Fourier data with the scalar resonance factor. The piecewise-constant future-event state has jump b_i f'_i; demodulated Fourier coefficients satisfy (8)–(9). At exact resonance the identities extend by varying λ for fixed g and fixed frequency, independently of basis choice. Inversion prescribes f through the inserted basis, then solves state coefficients, using square-summable unit-slab inverse divisors and uniform separated Bessel bounds. Reconstructing the coefficients from right-hand states is legitimate even at simultaneous exchanges: average over a unit interval, subtract the bounded finite list of intervening jumps, and telescope each finite slot lifetime. The analytic row perturbation in §5 has norm error O(ε) by the displayed convergent power-series estimate, and normalized rows rescale by factors bounded above and separated from zero. Triangular assembly then gives an isomorphism. The all-axis addendum replaces L by L/N while retaining A; the finite union of dual cosets has sparse equal-height horizontal differences and generic character shifts. Finite near-horizontal difference list ensures uniform δ, exactly the condition needed in the flow proof. This supplies all orientations. Priority: Kolountzakis lattice multitiles and preceding exchange/flow constructions credited; no exact general all-axis shared-fiber theorem located in targeted current checks. Add to R403 as clearly delimited sufficient-condition extension; Chen Dec18 polyhedral necessity does not supply this construction. See [riesz-flow-all-axes](supporting/riesz-flow-all-axes.md); [riesz-flow-multitile](supporting/riesz-flow-multitile.md); [riesz-sparse-real](supporting/riesz-sparse-real.md).

## Reviewed companion from the December campaign

# K1616 — PASS proof, RESCOPE priority, upgrade R403 only Lead simple-spectrum/lev-liu-riesz-polytopal-products-all-hadwiger-ranks.md. Essential supporting stationary measurable comparison is simple-spectrum/riesz-finite-perimeter-overlap.md §1 (already audited K1617); Part II exact dependency research/riesz-convex-bodies/FACETS.md at 7cd969449ea50530b93ed2b1849978f172010ac2 (read §§1–3 directly).  For a positive-volume polytopal A, not necessarily convex or connected, and arbitrary bounded measurable positive-volume B, exponential Riesz basis for A×B forces all proper-rank Hadwiger invariants of A zero, hence translational scissors congruence with equal-volume cube. No converse. **Priority warning:** Chen's public Dec18 2026 https://hexagonmath.org/2612.04016v1 (Zenodo 25392564; github.com/shiwei-math/convex-exponential-riesz-bases) Theorem 3 already establishes all-rank pure-polytopal necessity without product. K1616 first source commit d84bab4d63d88f89c51ebccb05661b7c69d4de19 Dec19 03:29+01 is later. Original Kiwi R403 convex polyhedral/facet proof first commit 4c272d2d0ba8c0bf61434641e92795b5e1b1c53c Dec14 23:07+01 (old main final change Dec16), independently precedes Chen's overlapping Thm1. Thus only product-factor extension may be described as new here, and Chen must be explicitly credited in the lead instead of the stale negative search. Orthogonal versions already Lev–Liu 2021 and Kolountzakis–Lev–Matolcsi 2023. Audit: checked exact crossed-product trace, normalized module copy construction, sheet trace formula and conditional Gram estimates in original FACETS.md. Those arguments do extend to arbitrary normal G/J because only commuting fixed-algebra projections, positivity/Hölder and the twisted multiplication identity are used. In K1616 §2, common-character line projection converts c_J to c_{J+β}, and reverse induction over a spanning list yields c_0≤C c_G. Finite tangential band and normalized orthogonal module copies give ε²u≤C√u contradiction, hence spanning words trace-compact. §3 lexicographic boundary signs via iterated Fubini avoid exceptional fixed affine slices. Hyperplane types with distinct last indices span G. Type ideals' product trace-compact; their quotient intersection zero by positive roots. Common-interior quotient identifies exclusive ranges, partial-isometry difference lies in each relevant sign ideal by inverse and functional calculus. §4 compressed cube Clifford odd involutions anticommute; in each ideal quotient fixed-coordinate flip remains, so squared linear interpolation uniformly bounded below modulo compact ideal. Local index invariance follows by finite low spectral projections and invertible high block elimination. On complement of full-type finite-sheet intersection, one sign absent, ordinary invertibility; on finite sheets index equals alternating dimensions. §5 cellwise face-flag signed measure follows from unique consistent active sign tuple and dimensions of successive faces, additive by decomposition. §6 shifted trace equations remove character weights by averaging positive squares of class sums. Arbitrary B sits in tangential band and requires precisely the separate measurable comparison previously checked. The proof appears sound at stated scope; no Lean check/external refereeing. See [lev-liu-riesz-polytopal-products-all-hadwiger-ranks](supporting/lev-liu-riesz-polytopal-products-all-hadwiger-ranks.md); [riesz-finite-perimeter-overlap](supporting/riesz-finite-perimeter-overlap.md).

## Reviewed companion from the December campaign

# K1617 — PASS, upgrade R403 Audited lead simple-spectrum/riesz-finite-perimeter-lattice-overlap-product-factor.md and companions simple-spectrum/riesz-finite-perimeter-overlap.md, simple-spectrum/riesz-lipschitz-overlap.md. A bounded finite-perimeter factor A with all positive-measure opposite-normal displacement overlaps in the lattice L, when A×B has a real exponential Riesz basis (arbitrary bounded measurable positive-volume B), must multitile by L∩Γ, where Γ is the ergodic hull eigenfrequency group; the index divides multiplicity. Conditional converse requires a basis for B. This is NOT a general arbitrary measurable multitiling equivalence. The comparison projection constructed by compact frequency bumps and hull translation yields uniform distance <1 from E(S−b), including measurable S via decomposable conjugacy and norm-continuous Fourier-fiber integral. The product version uses relative conditional Gram modules, with common finite trace of the two quotients and |B| scaling of the invariant subspace dimension. Ergodicity gives rank-one eigenfrequencies; spectral atomless pieces have infinite dimension and cannot have finite trace in this relative module because each invariant projection has integer fiber dimension. At reduced-boundary points Fubini with the finite spectral control measure supplies density alternatives, common normal lines, and opposite hits restricted to the finite bounded lattice list. Averaging over small opposite halfspace balls gives strongly convergent cutoff projections; both limits within γ<1 of the same continuous comparison. Quotient by common interior image gives equal finite ranks (relative trace in the product argument); no subtraction of infinite ranks. All same-normal atomic displacements also lie in L by re-centering at their positive partner and using a common negative hit. Periodization gradient cancels measurewise, giving a positive integer constant and full lattice rank. Index follows from lattice cosets. Lipschitz independent argument and general single-factor finite-perimeter proof also checked; converse single factor by Kolountzakis 1305.2632 Thm1. Current prior checks including Chen Dec18 polyhedral necessity did not furnish this lattice-controlled arbitrary finite-perimeter product result. See [riesz-finite-perimeter-lattice-overlap-product-factor](supporting/riesz-finite-perimeter-lattice-overlap-product-factor.md); [riesz-finite-perimeter-overlap](supporting/riesz-finite-perimeter-overlap.md); [riesz-lipschitz-overlap](supporting/riesz-lipschitz-overlap.md).

## Reviewed companion from the December campaign

# K1618 — PASS, nonconvex extension linked to R403 Audited paths simple-spectrum/riesz-gauss-euler.md, simple-spectrum/riesz-fourier-bohr.md, simple-spectrum/riesz-smooth-annulus.md. For C² bounded smooth domain in d≥2 admitting arbitrary real-frequency exponential Riesz basis, almost all regular directions have finite opposite-normal fibers paired in each hull eigenfrequency coset, same-sign equal derivative and opposite-sign negative derivative. Consequences: χ=0 in even d, no real-analytic or mean-convex bounded examples in any dimension; nevertheless explicit smooth planar annulus with no straight boundary arcs admits basis. Not characterizing all smooth nonconvex domains. Proof: regular Gauss inverse charts finite, rectifiable intersections with fixed displacement have parallel normals a.e.; spectral Fubini eliminates non-atomic boundary contribution on regular fibres. Stationary cutoff comparison and common-interior quotient give exact finite rank equality of opposite hits. Countable displacement equalities at density points of the relevant normal-chart level sets imply derivative matching. Signed Gauss degree gives Euler result in even ambient dimension; mean-convex support contradiction uses strictly positive curvature at a circumscribing supporting point. Real analytic continuation of opposite congruent patches forces entire components to be translates with opposite orientation, contradicting choice of an outermost maximal-volume component. The annular lattice multitile explicit construction uses smooth flat jets at corners and matched integer-translated wavy arcs; normal cancellation and integer multiplicity48 give basis by finite Vandermonde selection. The Fourier–Bohr companion's separate necessary estimates compare physical and frequency cutoffs in trace norm using HS cross terms and rank; finite phase boundary-union avoids uncontrolled sup, local stabilization plus smooth approximation yields uniformly bounded model-set bases, averaging equidistribution and uniform Riemann–Lebesgue yields the stated o(window-loss) Fourier bound. No claim that this auxiliary estimate yields the entire nonconvex classification. Wan's balls/shell results and prior convex obstruction must be credited; Chen's Dec18 result convex/polyhedral, not this smooth nonconvex pairing. See [riesz-gauss-euler](supporting/riesz-gauss-euler.md); [riesz-fourier-bohr](supporting/riesz-fourier-bohr.md); [riesz-smooth-annulus](supporting/riesz-smooth-annulus.md).

## Independent later work and product scope

[Shiwei Chen, December 18, 2026](https://hexagonmath.org/2612.04016v1), linked Zenodo 25392564, independently obtains polyhedrality and the symmetry/facet conditions, plus all-rank necessity for pure polyhedral sets. The first tracked Kiwi R403 proof commit 4c272d2d is December 14; dates alone do not establish priority of public accessibility. The December 19 product companion is scoped to the arbitrary measurable factor extension beyond Chen Theorem 3.
