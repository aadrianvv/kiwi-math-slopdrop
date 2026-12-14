# A codimension-two obstruction to \(C^2\) regularity for the affine-area graph obstacle

Research draft. Proposed proof, pending independent review.

## 1. Exact scope

For each \(n\ge3\) let \(B=B_1(0)\subset\mathbb R^n\), \(Q(x)=|x|^2/2\), and \(\alpha=1/(n+2)\). Maximize
\[
             A(u)=\int_B (\det \partial^2 u)^\alpha\,dx                 \tag{1}
\]
over convex functions equal to \(Q\) on \(\mathbb R^n\setminus B\) and satisfying \(u\ge\psi\) on \(B\). Here \(\partial^2 u\) denotes the a.e. Hessian. Equivalently we prescribe the trace \(1/2\) and the closed slope constraint \(|p|\le1\) on \(B\): the outward one-sided slopes glue convexly to \(Q\), and the converse follows by testing supporting planes on outward rays. For the gluing direction, the interior slope at a line's exit is at most the slope of \(Q\) there: the tangential component at the boundary must vanish, by the constant trace and the supporting inequality on the unit sphere, and the normal component is at most one. The proof can simply use the global convex extension formulation throughout.

**Theorem.** There is a \(C^\infty\) uniformly convex obstacle \(\psi\), smooth on a neighborhood of \(\overline B\) and strictly below \(Q\) on \(\partial B\), such that the unique maximizer of (1) is not \(C^2\) in any neighborhood of some point of the interior free boundary \(\partial\{u>\psi\}\cap B\). The data are invariant under rotations of the first two coordinates.

This is a graph problem, **not by itself a closed hypersurface theorem**. The functional and slope constraint are the affine-area case of the obstacle framework in [Liu and Zhou, (1.1)–(1.3)](https://arxiv.org/pdf/1204.1788#page=1), with the closed extension convention of [Trudinger and Wang (TW), §2](https://arxiv.org/pdf/math/0405541#page=9). The distinction between graph and enclosed maximization matters. The relevant closed-surface question is [Sheng, Trudinger and Wang (STW), final Remark (4)](https://maths-people.anu.edu.au/~wang/publications/3-MathZ2006.pdf#page=15).

[Trudinger and Wang, *The higher dimensional affine Bernstein and Plateau problems*, Theorems 2.3–2.4](https://arxiv.org/pdf/2610.09385#page=6), concerns interior regularity without an obstacle; the issue here is regularity across an interior **contact boundary**.

We argue by contradiction, supposing the indicated \(C^2\) regularity always holds for these smooth rotationally invariant obstacles. In particular each maximizer is \(C^2\) in a neighborhood of each interior contact: this is automatic at interior points of the coincidence set. We do not suppose a uniform modulus of continuity, uniform in the data. The construction uses the next two stability facts.

## 2. Existence, uniqueness, stability

The admissible class with fixed exterior datum, before imposing an obstacle, is compact in the uniform norm on \(\overline B\), by the slope bound. We work near obstacles admitting a strictly feasible convex function \(S\), with a positive minimum gap on \(\overline B\). The graph functional is upper semicontinuous by the standard upper semicontinuity of affine area (TW, Lemmas 2.1–2.2); here there is no boundary loss, since for measurable \(E\subset B\),
\[
 A(u,E)\le |E|^{1-\alpha}|B|^\alpha
\]
by the slope bound and the Monge–Ampère measure formula. For example on compact subballs the upper bound in the limit follows by Jensen on a fine partition with boundaries null for the limiting Monge–Ampère measure, followed by differentiation of that measure; the cell densities raised to \(\alpha<1\) are uniformly integrable by the displayed estimate. Also \(A\) is concave by concavity of the determinant root and of \(t^{n\alpha}\). Hence the maximum is attained.

For clarity, the uniqueness proof in TW, Lemma 2.3 and Theorem 2.1, works here because its replacement is upwards. If the Monge–Ampère measure \(\lambda\) of a maximizer has a nonzero singular part, take a ball \(D\Subset B\) on which its total mass strictly exceeds \(\int_D (\det\partial^2u+1)\), by measure differentiation. Solve the Aleksandrov Dirichlet problem on \(D\) with that latter density and boundary data \(u\), obtaining \(v\). The open set \(\{v>u\}\) is nonempty: if \(v\le u\), the subgradients of \(u\) in \(D\) occur for \(v\) there as well, by minimizing after subtracting an interior supporting plane of \(u\), contradicting the strict mass inequality. Replacing \(u\) on \(D\) by \(\max(u,v)\) is convex (on each line it raises the function only in the interior with matching endpoint values), respects the obstacle and strictly increases (1). On the coincidence set the a.e. Hessians of functions agreeing there agree a.e. there, by the quadratic expansions at density points. This contradiction excludes the singular part. For two maximizers, equality in concavity forces equality of the determinants a.e. by strict concavity of \(t^{n\alpha}\); both Monge–Ampère measures therefore agree. Uniqueness follows by the Aleksandrov comparison principle.

Write \(u_\psi, V(\psi)\) for the maximizer and its value. For uniformly convergent obstacles with common strict feasibility, the values converge and the maximizers converge uniformly. Indeed the upper limit follows by compactness and upper semicontinuity. For the lower limit use \((1-t)u_\psi+t S\), feasible for nearby obstacles for every fixed \(t>0\), and then concavity as \(t\downarrow0\). Uniqueness identifies all limit points. It also implies rotational symmetry of the maximizer when the obstacle is symmetric.

## 3. Smooth stability on a free ball

Suppose maximizers \(u_j\to u\) uniformly, and on a fixed open ball \(D\Subset B\) each \(u_j\) is strictly above its obstacle. Suppose \(u\) is smooth uniformly convex there. On every smaller compact ball, for all sufficiently large \(j\), the \(u_j\) are smooth locally uniformly convex and converge to \(u\) in every fixed \(C^k\) norm.

Here are the precise regularity inputs. On any ball compact in \(D\) the \(u_j\) are affine maximal: a compact replacement improving the area, respecting convex gluing but ignoring the obstacle, would still improve it by concavity after small interpolation, respecting the positive gap. This applies also to the TW class with the same trace and restricted normal image on such a ball, which glues convexly to the exterior by TW, §2. On a smaller ball, at each point choose a sphere of a fixed small radius about that point still in \(D\). Uniform convexity of the limit gives strict separation at the midpoint between the center and every point of the sphere, uniformly in both points. The same holds for large \(j\), hence by convexity strict separation from the linear interpolation at every intermediate point on every ray. After subtracting the center value this is precisely the cone hypothesis of [STW, Lemma 2.3](https://maths-people.anu.edu.au/~wang/publications/3-MathZ2006.pdf#page=5). Thus \(u_j\) are smooth strictly convex there, and locally uniformly convex by [TW, Theorem B](https://arxiv.org/pdf/math/0405541#page=3).

To see uniform estimates, restrict to a further compactly contained ball. The sequence now has a common positive lower bound function for the modulus of strict convexity in [TW, (4.5)](https://arxiv.org/pdf/math/0405541#page=16). Indeed for each fixed distance \(r>0\) the supporting-plane gaps for pairs at least \(r\) apart have a positive infimum: in the tail by uniform convergence and convergence of subgradients to the smooth limiting gradient on compact subsets (also directly by difference quotients); for the finite head by strict convexity on a larger ball. Empty distance ranges impose no restriction. Thus TW, Lemmas 4.1–4.2 and Theorem 4.2, give the interior determinant bounds and uniform \(C^{4,\beta}\) estimates for fixed \(0<\beta<1\), since the affine maximal equation has zero right side. Interior bootstrapping in that equation and the determinant equation gives all fixed higher estimates, by uniform ellipticity on smaller balls. Compactness and identification of the uniform limit prove the claimed \(C^k\) convergence. We will choose small parameters **after** fixing the balls, cutoffs and finite derivative orders at each step.

## 4. Reaction and a localized strict loss

Write \(x=(x',z)\in\mathbb R^2\times\mathbb R^{n-2}\) and \(P=\{x'=0\}\). Under the contradiction hypothesis, near any compact set of contacts the maximizer \(u\) is \(C^2\) and uniformly convex, since \(D^2u\ge D^2\psi>0\) at contacts. On such an open neighborhood \(N\Subset B\), put \(F(H)=(\det H)^\alpha\), \(C_u=DF(D^2u)\). Then the distribution
\[
                 \tau(\phi)=-\int C_u:D^2\phi                         \tag{2}
\]
is a nonnegative measure supported on contact, by compact upward variations for nonnegative tests and two-sided variations for free tests. The coefficient \(C_u\) is continuous there.

**No mass on \(P\).** For \(\phi\ge0\) smooth compactly supported in \(N\), test against \(\phi(x)\chi(x'/r)\), \(0\le\chi\le1\) smooth, compactly supported and one near zero. The \(L^1\) norm of the Hessian of this test is uniformly bounded because the tubular volume is \(O(r^2)\). For any smooth coefficient replacing \(C_u\), integration by parts twice gives a limit zero. Uniform approximation of the continuous coefficient then proves a limit zero for (2). Positivity gives \(\tau(P\cap N)=0\).

We record a variation detail. Suppose a maximizer \(u\) is smooth or \(C^2\) uniformly convex near the support of \(k\in C_c^\infty(B)\), \(v\) is another convex function with the same exterior data, and
\[
                   u_s=(1-s)u+s(v+k)
\]
respects the obstacle for small \(s>0\). It is convex for sufficiently small \(s\), by the lower Hessian bound on that neighborhood. Moreover
\[
 A(u_s)-A(u)\ \ge\ s(A(v)-A(u))+s\int C_u:D^2 k+o(s).                  \tag{3}
\]
Use concavity first for the uncorrected interpolation and then differentiate only the change due to \(s k\). The matrices along this latter change are uniformly positive on the support, so \(DF(H)=\alpha F(H)H^{-1}\) is dominated in norm by \(C(1+(\operatorname{tr}\partial^2 v)^{n\alpha})\), integrable locally by convexity. This justifies dominated convergence even for nonsmooth \(v\).

In particular lowering an obstacle by a smooth nonnegative function \(k\) supported in a smooth uniformly convex region where (2) vanishes does not change the maximizer. Indeed for any relaxed competitor \(v\), \(v+k\) clears the old obstacle, and (3) implies \(A(v)\le A(u)\). Conversely, if raising the obstacle by \(t b\), \(b\ge0\) smooth compactly supported in a ball \(D_0\Subset B\), strictly lowers the value, then the new maximizer has positive reaction in \(D_0\), in a neighborhood of the contacts there. To check this, write \(v\) for the old maximizer, \(u\) for the new one. Take \(N\Subset D_0\) as above about the compact set \(E=\operatorname{supp} b\cap\{u=\psi_{\rm new}\}\). If (2) vanishes there, choose smooth \(k\ge0\) supported in \(N\) and at least \(t\|b\|_\infty\) near \(E\) (zero if \(E\) is empty). Then \(u_s\) clears the new obstacle: near \(E\) by the correction, on the remaining compact part of \(\operatorname{supp}b\) by positive slack for small \(s\), and elsewhere by feasibility of \(v\) for the old obstacle. Now (3) contradicts \(A(v)>A(u)\).

By the no-mass observation there exists \(\eta\in C_c^\infty(D_0\setminus P)\), \(\eta\ge0\), supported in that uniformly convex neighborhood and with \(\tau(\eta)>0\). Moving \(u\) to \(u-s\eta\) has strictly positive first derivative of area. Consequently for a sufficiently small fixed \(s>0\),
\[
                  V(\psi_{\rm new}-s\eta)>V(\psi_{\rm new}).           \tag{4}
\]
This strict inequality persists under sufficiently small uniform changes of the obstacle by §2, with the same \(s,\eta\). Whenever it holds, **some contact lies in \(\operatorname{supp}\eta\)**: otherwise a small interpolation towards a better relaxed competitor respects the unrelaxed constraint by compact slack and increases the area. This is how we retain off-axis contacts, without assuming continuity of the contact set.

## 5. Induction

Choose a small \(\varepsilon>0\) and a smooth nonnegative function \(\theta\) of \(|x|^2\) vanishing on a central ball and positive near \(\partial B\). Start with
\[
              \psi_0=Q-\varepsilon(|x'|^2+\theta(|x|^2)).
\]
Take \(\varepsilon\) so small that \(D^2\psi_0\ge(3/4)I\) on a neighborhood of \(\overline B\). A common strict competitor for all sufficiently small changes is \(S=Q+\lambda(1-|x|^2)\) on \(B\) and \(Q\) outside, for fixed \(0<\lambda<1/2\). The first maximizer \(u_0\) is \(Q\) since the total Monge–Ampère mass in \(B\) is at most \(|B|\), and Jensen gives \(A\le |B|\).

At step \(j\ge0\) we have symmetric smooth \(\psi_j\) and maximizer \(u_j\). For some \(r_j>0\), decreasing to zero with \(r_{j+1}<r_j/8\), we have on \(B_{r_j}\)
\[
 u_j\ \text{smooth uniformly convex and solving the free equation},\qquad
                \psi_j=u_j-\varepsilon|x'|^2.                         \tag{5}
\]
The free equation means (2) is zero on the whole ball, even on its axis. These properties hold at the initial step.

Pick a ball \(D_j\) centered on \(P\) with closure in \(B_{r_j}\setminus\overline B_{r_j/2}\), possible since \(n\ge3\). Choose a smooth symmetric nonnegative bump \(b_j\) supported there and positive at its center. Also choose a symmetric cutoff \(\zeta_j\) supported in \(B_{r_j/2}\), nonnegative and one on \(B_{r_j/3}\). First lower \(\psi_j\) by \(\lambda_j\zeta_j\), with \(\lambda_j>0\) as small as desired. By §4 and (5) the maximizer is still \(u_j\). Now raise that lowered obstacle by \(t b_j\), \(t>0\) small, to obtain
\[
            \widehat\psi_t=\psi_j-\lambda_j\zeta_j+t b_j.
\]
The value strictly decreases since \(u_j\) is excluded at the center of \(D_j\), and the lowered problem had a unique maximizer. Denote the new maximizer by \(\widehat u_t\). By §4 there is an off-axis test with (4) inside \(D_j\) for this new problem.

As \(t\downarrow0\) with \(\lambda_j\) fixed, \(\widehat u_t\to u_j\) uniformly. In particular the central ball \(B_{r_j/3}\) is free for all sufficiently small \(t\) since the lowered obstacle there had slack at least \(\lambda_j\). By §3 we have convergence in every fixed \(C^k\) norm on \(\overline B_{r_j/4}\). Fix a symmetric cutoff \(0\le\xi_j\le1\), one on \(B_{r_{j+1}}\) and supported in \(B_{r_j/4}\), and set
\[
 \psi_{j+1}=\widehat\psi_t+
       \xi_j(\widehat u_t-\varepsilon|x'|^2-\widehat\psi_t).           \tag{6}
\]
The bracket on this support is \(\lambda_j+\widehat u_t-u_j>0\) for small \(t\). Thus this last change can only tighten the constraint and still allows \(\widehat u_t\), so \(u_{j+1}=\widehat u_t\). It satisfies (5) on the new ball, having solved the free equation before (6). The test (4) in \(D_j\) still works: the solution and obstacle there have not changed, and the same downward variation is feasible for the correspondingly relaxed problem.

Here are explicit choices of tolerances. At each step we can make \(\psi_{j+1}-\psi_j\) arbitrarily small in \(C^{j+2}\): with all radii and cutoffs fixed it is the sum
\[
 \lambda_j(\xi_j-\zeta_j)+t b_j+\xi_j(\widehat u_t-u_j).
\]
First make the first term as small as needed by taking \(\lambda_j\) small; then take \(t\) small by §3. Intermediate obstacles can likewise be kept inside a fixed small \(C^2\) neighborhood guaranteeing uniform convexity and common strict feasibility. Require the \(C^{j+2}\) norms of the changes to be at most \(2^{-j-2}\delta\), with \(\delta>0\) sufficiently small for this neighborhood. All changes have common compact support inside \(B\), so the limit is smooth on a neighborhood of \(\overline B\), uniformly convex, and unchanged near the boundary.

In addition, when stage \(j\) has been reached, put \(d_j=r_j/2\). Fix \(\sigma_j>0\) so that within uniform distance \(\sigma_j\) of \(\psi_j\) all previously obtained strict inequalities (4) still hold, and both obstacle and maximizer differ from their stage-\(j\) counterparts in uniform norm by less than \(2^{-j}d_j^2\). This is possible by §2 and the finite number of tests then in use. Require also for every step \(m\to m+1\) that
\[
       \|\psi_{m+1}-\psi_m\|_\infty
        <\min_{0\le j\le m} 2^{-(m-j+2)}\sigma_j .
\]
The minimum is finite and positive, and the preceding choices permit it. The entire tail after step \(j\) costs at most \(\sigma_j/2\), and in particular the old tests persist through the induction.

## 6. Contradiction

Let \(u_\infty\) maximize for \(\psi_\infty\), the smooth limit. By the persistent strict tests there is an off-axis contact in every \(D_j\). These contacts accumulate at the origin. For \(h=u_\infty-\psi_\infty\) we have \(h(0)=0\) and, simultaneously for every unit \(e\in\mathbb R^2\times\{0\}\),
\[
       h(d_j e)=\varepsilon d_j^2+O(2^{-j}d_j^2)
\]
by (5) and the chosen uniform tolerances. Thus the origin belongs to the interior free boundary.

If \(h\) were \(C^2\) on a neighborhood of zero then, since \(h\ge0\), \(Dh(0)=0\), and the displayed secants would imply
\(D^2_{x'x'} h(0)=2\varepsilon I_2\). Therefore \(D^2_{x'x'} h\ge\varepsilon I_2\) in a smaller ball. Rotational symmetry gives \(D_{x'}h(0,z)=0\) along its axis. Integration along each transverse segment now yields
\[
 h(x',z)\ge h(0,z)+\tfrac{\varepsilon}{2}|x'|^2,
\]
ruling out all nearby off-axis contact, a contradiction. If the assumed regularity already failed at a finite stage, that stage itself provided the claimed smooth obstacle. In either case the theorem follows. \(\square\)
