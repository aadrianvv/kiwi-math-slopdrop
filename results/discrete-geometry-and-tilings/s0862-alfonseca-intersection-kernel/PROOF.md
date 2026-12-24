# Every prescribed visibility kernel allows a nonconvex intersection body

Research draft, 18 December 2026. For independent proof and priority review.

Let \(d\ge3\). A starbody here is a compact origin-star-shaped set with positive continuous radial function, and its visibility kernel is \(\mathrm{ker}\,K=\{a\in K:[a,x]\subset K\ \forall x\in K\}\). The intersection body \(IK\) has radial function \(\rho_{IK}(u)=|K\cap u^\perp|_{d-1}\).

**Theorem A.** Every nonempty compact origin-symmetric convex set \(C\subset\mathbb R^d\), including lower-dimensional sets and \(\{0\}\), is exactly the visibility kernel of an origin-symmetric starbody \(K\) for which \(IK\) is not convex. For any sufficiently large fixed \(R\), \(K\) can be made arbitrarily radially close to \(RB_2^d\). If \(C\) has interior, \(K\) is radially Lipschitz. In this case \(C\) itself is another starbody with exactly the same kernel and with convex intersection body.

Thus no value of the visibility kernel alone is sufficient for convexity of the intersection body in the stated starbody class. No smoothness is claimed for the exact-kernel construction.

**Theorem B (if the intended data are instead the convex hull).** For an origin-symmetric convex body \(C\subset\mathbb R^d\), every origin-symmetric starbody \(K\) with \(\mathrm{conv}\,K=C\) has convex intersection body if and only if \(\overline{\mathrm{ext}\,C}=\partial C\), in which case necessarily \(K=C\). Otherwise the negative examples can have gauge arbitrarily close to the gauge of \(C\) in Lipschitz norm, and \(\mathrm{ker}\,K\supset(1-\epsilon)C\) for any prescribed \(\epsilon>0\).

**Question and prior.** [Alfonseca's Problem 3 in the 2013 AIM list, PDF pp.2–3](https://aimath.org/pastworkshops/sectionsconvexproblems.pdf#page=2) asks what conditions on the “convex kernel” of an origin-symmetric starbody imply convexity of \(IK\). The sheet prints “the intersection of all convex bodies \(M\) such that \(m\subseteq K\).” Reading the lower-case \(m\) as \(M\) makes that intersection empty by taking disjoint small interior balls (or makes it \(\{0\}\) if one silently restricts to origin-containing bodies). In the standard usage of [Klee, *A theorem on convex kernels* (1965), opening definition](https://doi.org/10.1112/S0025579300005180) and [Hansen–Herburt–Martini–Moszyńska, §4](https://doi.org/10.1007/s00010-020-00720-7), the convex kernel is the set of star centers. Theorem A treats that standard meaning. Theorem B treats a separate repaired reading that reverses the printed inclusion, so that one intersects convex supersets and gets the convex hull; it is not the literally printed definition.

Precisely prescribing a visibility kernel is classical: [Melzak 1959, Theorem 3, printed pp.178–179](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/D49679DAA97A7876C45F1B4AEE4B5FEC/S0008439559051219a.pdf/div-class-title-a-class-of-star-shaped-bodies-div.pdf#page=4) does so in a nearly spherical shell in dimension three using outgoing notches, and explicitly suggests a nonball extension. Klee above and [Breen 1981](https://doi.org/10.1090/S0002-9939-1981-0614890-9) address admissible kernels. We use a precise variant of Melzak's construction which preserves a strict intersection-body nonconvexity witness and treats symmetry and dimension explicitly. [Kim–Yaskin–Zvavitch 2011](https://arxiv.org/abs/1006.1546) study quantitative \(p\)-convexity of intersection bodies, while [Sakata 2023/2024](https://doi.org/10.4153/S0008439523000681) studies convexification by adding a ball radially, not preserving a prescribed kernel. [Busemann 1949](https://doi.org/10.1073/pnas.35.1.27) gives convexity for centrally symmetric convex inputs. Targeted searches found no matching exact-kernel/nonconvex-intersection conclusion.

## 1. A stable radial dent witness

Fix orthogonal unit vectors \(\nu,w\). Take a nonnegative smooth even cutoff \(\chi\le1\) on the sphere, supported in arbitrarily small opposite caps about \(\pm w\) and identically one on smaller caps. Fix a nonnegative smooth even \(\phi\), supported in \((-1,1)\), with \(\phi(0)=1\). Set \(\tau=3\eta\), \(b=\eta^{3/2}\), and
\[
 q_\eta(x)=|x|\,\chi(x/|x|)\phi\big((x/|x|)\cdot\nu/\eta\big),\qquad q_\eta(0)=0.
\]
Its homogeneous extension is Lipschitz with constant \(O(\eta^{-1})\): the spherical gradient and value bound the Euclidean gradient away from zero, and splitting a segment through zero gives the same global bound. For \(g\) the gauge of an origin-symmetric convex body \(P\), let \(K_0\) have gauge \(g+bq_\eta\). For \(P=RB_2^d\), instead use \(g+(b/R)q_\eta\), which merely fixes the units.

The central profile decreases at \(\nu\) by at least \(c b\) with \(c>0\) independent of small \(\eta\): on a fixed positive-measure set in \(S^{d-1}\cap\nu^\perp\) the perturbation equals \(b\) (or \(b/R\)), and the reciprocal-to-\((d-1)\)-st-power section integrand strictly decreases there with derivative bounded away from zero in the relevant compact interval. At \(\nu_\pm=\cos\tau\,\nu\pm\sin\tau\, w\), the profiles are unchanged: in either equator, \(|\omega\cdot\nu|=\tan\tau\,|\omega\cdot w|\) and \(|\omega\cdot w|\ge1/2\) on the cutoff support, so \(\phi=0\) there. The radial intersection with the chord between \(\rho_{IP}(\nu_\pm)\nu_\pm\) is at
\[
 \frac{2\cos\tau}{G(\nu_+)+G(\nu_-)},\qquad G=1/\rho_{IP}.
\]
If \(G\) has a second-order Taylor expansion at \(\nu\) as a homogeneous function, this exposure is \(\rho_{IP}(\nu)+O(\tau^2)\): the first-order terms in \(w\) cancel. The dent loss \(c b\) dominates \(\tau^2\), so \(IK_0\) is strictly nonconvex. This applies in particular to a ball. The strict chord witness survives sufficiently small uniform radial changes of \(K_0\), by the section formula \(\rho_{IK}(u)=\frac1{d-1}\int_{S^{d-1}\cap u^\perp}\rho_K^{d-1}\) and the continuous harmonic-mean expression for the two endpoints.

We also use the following direct kernel estimate. If \(K_0\) has gauge \(g+F\), where \(g\) is a convex gauge, \(F\) is positively homogeneous and Lipschitz, and the sum is positive off zero, then
\[
 g((1-t)a+tx)+F((1-t)a+tx)\le t(g(x)+F(x))+(1-t)(g(a)+\mathrm{Lip}(F)|a|).
\]
Hence \(g(a)+\mathrm{Lip}(F)|a|\le1\) implies \(a\in\mathrm{ker}\,K_0\). For \(P=RB_2^d\), \(\mathrm{Lip}(F)=O(b/(R\eta))\), so \(RB_2^d/2\subset\mathrm{ker}\,K_0\) for small \(\eta\). As an uncomplicated separate consequence, using \(b=\eta^s\) for \(1+\alpha<s<2\) gives smooth starbodies with nonconvex intersection body arbitrarily close to the ball in \(C^{1,\alpha}\), for every \(0\le\alpha<1\). The estimate follows from spherical first and second derivative bounds \(O(b/\eta)\), \(O(b/\eta^2)\), using the first bound on distances at least \(\eta\) and the second on smaller distances. This is a statement about the seed, not the exact-kernel outputs.

## 2. Exact visibility kernels with the witness intact

Take \(R>10(1+\max_{x\in C}|x|)\). Use the ball seed in §1, with the two cutoff caps chosen small as below, so \(K_0\subset RB_2^d\) and \(K_0\) equals this ball away from those caps. Let \(u_j\) be unit vectors whose every tail is dense, and choose numbers \(1\ge\epsilon_j\downarrow0\). Put
\[
 C_j=C+\epsilon_j B_2^d,\quad h_j=h_{C_j}(u_j),\quad H_j=\{x:u_j\cdot x=h_j\}.
\]
Choose a support point \(c_j\in C\) at \(u_j\), and put \(b_j=c_j+\epsilon_j u_j\). The unit outward normal of \(C_j\) at \(b_j\) is unique: every supporting plane there also supports the inner ball \(c_j+\epsilon_j B_2^d\) at that point. The halfspaces \(H_j^-\) containing \(C\) have intersection \(C\): for any \(a\notin C\), \(a\cdot u-h_C(u)\) exceeds a positive constant on an open set of directions, and arbitrarily late indices meet it.

For \(p\in H_j\) of radius \(r>R/2\) remove the open outgoing cone
\[
 Q_j(p)=\{p+s(p-c):s>0,\ c\in\mathrm{int}\,C_j\}.
\]
It is convex and open and its closure is the same cone with \(s\ge0,c\in C_j\). Indeed \(p\) is a positive distance from \(C_j\), so any convergent vector in this parametrization has bounded \(s\). The open cone equals the interior of its closure since it is open, convex and full dimensional. For any \(x=p+s(p-c)\) in its closure with \(s>0\), letting \(M=\sup_j\max_{z\in C_j}|z|<R/10\), one has
\[
 |x|\ge r+s(r-M).
\]
Thus within \(RB_2^d\) this cone lies above radius \(r\) apart from its tip, and the distance from \(p\) is at most \((R-r)(r+M)/(r-M)\). In particular its angular footprint is in a spherical cap of radius \(O((R-r)/R)\) about \(p/r\), with uniform constant for \(r>R/2\).

Here is the selection of the tips and witness points. For any \(r\in(R/2,R)\), possible tip directions on \(H_j\cap rS^{d-1}\) form the round \((d-2)\)-sphere \(\{\omega:\omega\cdot u_j=h_j/r\}\) of radius bounded below by an absolute positive number. The relative measure on any such sphere of the intersection with an ambient angular cap of radius \(a\le1/10\) is at most \(A_d a^{d-2}\), since a nonempty intersection has ambient diameter at most \(2a\) and hence lies in a cap of comparable radius on the round \((d-2)\)-sphere. This is why \(d\ge3\) is used. From the outset choose the two seed caps so these bounds sum to less than \(1/4\). Choose radii \(a_j>0\) with \(2A_d\sum_j a_j^{d-2}<1/4\) and \(a_j\le1/10\). At stage \(j\) choose \(r_j<R\) arbitrarily close to \(R\), increasing to \(R\), above the radii of every earlier witness, all \(r_j\) above \(R-\epsilon\) for a tolerance \(\epsilon>0\) to be fixed. Choose \(r_j\) close enough that any cone footprint bound is at most \(a_j/2\). Pick \(p_j/r_j\) on its tip sphere outside the closed seed caps and all previous closed caps of radius \(a_i\) about \(\pm p_i/r_i\); their total relative measure is strictly below one. Remove \(Q_j=Q_j(p_j)\) and \(-Q_j\). The point
\[
 q_j=p_j+s_j(p_j-b_j)
\]
with sufficiently small \(s_j>0\) lies inside \(K_0\), is below radius \(R\), and lies outside all previous cones and its own opposite cone. These follow from the open margins of its angular location, \(r_j<R\), and from avoiding the seed caps. The own cone supports \(H_j\) and has \(q_j\) on its boundary; later cones never meet \(q_j\) by their radial thresholds. This completes the induction.

Set \(K=K_0\setminus\bigcup_j(Q_j\cup-Q_j)\). For \(a\in C_j\), a segment \([a,x]\) with \(x\notin Q_j(p_j)\) cannot meet this cone: if \(y=(1-t)a+tx=p_j+s(p_j-c)\) is in the cone for \(0<t\le1\), then \(x=p_j+s'(p_j-c')\) with \(s'=(s+1-t)/t>0\) and \(c'=(s c+(1-t)a)/(s+1-t)\in\mathrm{int}\,C_j\). Accordingly \(C\subset\mathrm{ker}\,K\); the finite stage through \(j\) even has kernel containing \(C_j\). All stages are compact and symmetric. If \(r B_2^d\) is in the visibility kernel, the stage gauge is \(1/r\)-Lipschitz: rewrite \(y/(g(x)+|y-x|/r)\) as a convex combination of \(x/g(x)\) and a vector in \(r B_2^d\), and then interchange \(x,y\). Thus the finite stages are starbodies. The final radial functions differ uniformly from that of stage \(j\) by at most \(R-r_{j+1}\), because no further removal penetrates \(r_{j+1} B_2^d\). Hence the final radial function is positive and continuous, Lipschitz when \(C\) has interior.

To see the converse inclusion of kernels, \(q_j\) belongs to \(K\). The inward unit normal of \(\overline{Q_j}\) at \(q_j\) is uniquely \(u_j\). Every supporting plane of a cone at a non-tip boundary point contains the ruling through the tip (both scaling inequalities give equality on that ruling). An inward normal \(v\) thus satisfies \(v\cdot p_j=v\cdot b_j\ge v\cdot c\) for all \(c\in C_j\). The unique normal at \(b_j\) gives \(v=u_j\). If \(u_j\cdot a>h_j\), the segment from \(q_j\) towards \(a\) therefore immediately enters \(Q_j\): otherwise separating inward unit normals at a sequence \(q_j+t(a-q_j)\) outside the interior would limit to \(u_j\) and would satisfy \(u_j\cdot(a-q_j)\le0\), a contradiction. Thus \(a\) cannot see \(q_j\). Taking all \(j\) proves \(\mathrm{ker}\,K=C\).

Finally \(K_0\cap(R-\epsilon)B_2^d\subset K\subset K_0\), so choose \(\epsilon\) in advance sufficiently small to preserve the strict witness in §1. Both the seed dent and \(\epsilon\) can be made arbitrarily shallow at the fixed \(R\). This proves Theorem A.

## 3. The alternative convex-hull reading

Every extreme point of the convex hull of a compact set belongs to the set, by finite convex combinations. If the extreme points are dense in \(\partial C\) and \(K\) is a closed origin-star-shaped body with \(\mathrm{conv}\,K=C\), the whole boundary and then \(C\) itself belong to \(K\). Conversely suppose there is a relatively open boundary patch missing \(\overline{\mathrm{ext}\,C}\). Its radial image \(U\) is open on the sphere, and \(-U\) is also such a patch. The directions \(\nu\) for which \(\nu^\perp\) meets \(U\) on the sphere form a nonempty open set: the normalized projection of a fixed witness in \(U\) remains in \(U\) under small tilt. By Busemann, \(G=1/\rho_{IC}\) extended homogeneously is a convex gauge. By Alexandrov's twice-differentiability theorem a second-order Taylor expansion exists almost everywhere, and by homogeneity this holds for surface-almost every direction. We can therefore choose such a \(\nu\) in the open set, and \(w\in U\cap\nu^\perp\).

Apply §1 with \(P=C\), choosing the cutoff caps inside \(U\cup(-U)\). The dent retains all extreme points and stays inside \(C\), so its convex hull is still \(C\). Its intersection body has the strict chord obstruction from §1. The added gauge perturbation has Lipschitz norm \(O(\eta^{1/2})\) on the sphere, and the kernel estimate gives \((1-\epsilon)C\subset\mathrm{ker}\,K_0\) for arbitrarily small \(\epsilon\). This proves Theorem B.
