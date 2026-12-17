# Every planar Steiner sequence converges in shape

Research draft, 17 December 2026. Planar resolution of Bianchi–Burchard–Gronchi–Volčič (2012), Open Problem 6.2. No claim in dimension ≥3.

## 1. Theorem and exact dichotomy

For every sequence of planar directions $(u_n)$ there exists a sequence of rotations $(R_n)$ about the origin, depending only on the directions, such that for every nonempty compact $K$ the rotated iterates $R_n S_{u_n}\cdots S_{u_1}K$ converge in Hausdorff distance and in symmetric difference. The rotations can be described explicitly in terms of the angular increments. Write $u_n=(\cos\theta_n,\sin\theta_n)$, with any real representatives, and set $\alpha_n=\theta_n-\theta_{n-1}$ for n≥2.

* If there is no positive integer m such that $\sum_{n\ge2}\sin^2(m\alpha_n)<\infty$, the original iterates converge to the centered equimeasurable ball for every K; use the identity rotations.
* If such an m exists, let $\epsilon_n$ be the signed difference of $\alpha_n$ from a nearest multiple of $\pi/m$ (choose ties arbitrarily). Rotate the nth iterate by $-\sum_{j=2}^n\epsilon_j$. The rotated sequence converges for all K; its limit is Steiner invariant in every corrected direction recurring infinitely often.

The second item is not a claim of failure to round whenever the angle sum condition holds. The original Theorem 2.2 of Bianchi et al. treats square-summable ordinary angle increments; the new issue is square-summability **modulo a finite angular lattice** and the complete reduction to that case when rounding fails.

## 2. Offset estimates used from the companion

For $C^\delta=C+B_\delta$, use compact-set Steiner symmetrization (nonempty zero-length fibres become singletons). We use three elementary parallel-set facts detailed in [*The low-discrepancy Steiner problem, with a sharp planar logarithmic threshold*](steiner-low-discrepancy-sharp-threshold.md), §§2,4. Each is recalled here to specify all hypotheses.

(i) $(S_u C)^\delta\subset S_u(C^\delta)$. This follows by one-dimensional Brunn–Minkowski on sums of nonempty fibres, and $S_u B_\delta=B_\delta$. Steiner is nonexpansive in the symmetric-difference metric and continuous there in its direction: compare the centered fibre intervals for the former, and conjugate by a rotation tending to the identity for the latter.

(ii) If $C$ lies in a fixed centered ball and $\delta>0$ is fixed, write $\mathcal E(A)=\int_A(1+|x|^2)\,dx$. Then
$$
 |C^\delta\triangle S_u(C^\delta)|^2
 \le C_\delta\bigl(\mathcal E(C^\delta)-\mathcal E(S_u(C^\delta))\bigr).
 \tag{1}$$
On a fibre of length l, exchange of mass a with the centered interval loses at least $la^2/2$ in second moment, by moving the exchanged mass just across its endpoints. Fibrewise Cauchy–Schwarz then gives (1), since $\int l^{-1}$ is uniformly bounded on the projection of a fixed offset. For clarity, at transverse point y of distance s<δ from the projection P of the *original* compact C, the ball about a closest original point gives a chord $l\ge2\sqrt{\delta^2-s^2}$. Parallel volumes in the transverse space satisfy $V_P(t)\le(t/r)^{d-1}V_P(r)$ for $t\ge r>0$, by radially contracting the finite-set Voronoi cells and taking finite nets. Thus the layer near $s=\delta$ has volume O of its thickness, making this reciprocal chord integrable uniformly. There is no smoothness or convexity assumption on C.

(iii) Hausdorff convergence of compact sets in a bounded ball gives L¹ convergence of indicators of each fixed positive parallel offset. One can sandwich by offsets with radii $\delta\pm\eta$ and use the same parallel volume bound in the ambient space. If the iterates are obtained by Steiner steps and rotations, volume of the original sets is preserved and each fixed offset volume is nonincreasing by (i). Thus a Hausdorff cluster point has the original volume: one inequality is Hausdorff outer containment, the other follows by shrinking the offset volumes to zero offset. These facts also appear in [Bianchi et al., Lemma 3.1](https://arxiv.org/pdf/1206.2041#page=5). For an offset, equality a.e. with its reflection implies exact equality, because offsets and their reflections are closures of their interiors. A radial offset which is Steiner invariant in any one direction modulo null sets is a centered ball: along almost every fibre with transverse radius q, radial membership on $(q,\infty)$ must give an initial interval (change $t>0$ to $\sqrt{t^2+q^2}$); take good q↓0 and use the closure-of-interior property.

In all processes below the bounded-ball assumption holds, since Steiner and rotations preserve inclusion in a centered ball. The orbit of compact sets is precompact in the Hausdorff metric.

## 3. Failure to round forces an angular lattice

Write $K_n=S_{u_n}K_{n-1}$, where $K_0=K$. If there is a Hausdorff subsequence tending to a centered ball B, it is the equimeasurable ball by §2(iii), and in fact the whole sequence converges to it in both metrics. Indeed the outer radii are nonincreasing and hence approach the subsequential radius. With all original volumes fixed and all iterates inside the shrinking centered outer balls, symmetric difference from B goes to zero. A point of B at some fixed positive distance from an iterate would produce a positive deficit in that volume intersection, uniformly over B by compactness (if the radius is zero, outer radius alone suffices). Thus Hausdorff convergence follows.

Suppose K does **not** round. Every Hausdorff cluster point L of the $K_n$ is Steiner invariant in some direction modulo null sets at every positive offset. To see this, choose a further subsequence on which the last directions $u_n$ tend to u. Since $S_{u_n}K_n=K_n$, inclusion §2(i) and equal volumes show $S_{u_n}K_n^\delta=K_n^\delta$ a.e.; use §2(i),(iii) to pass to $S_uL^\delta=L^\delta$ a.e. There is a fixed δ>0 for which **no** cluster point L has radial offset $L^\delta$ modulo null sets. Otherwise along a sequence δ↓0 choose cluster points with radial offsets. Those offsets would be centered balls by the inherited Steiner invariance, and each underlying point L is at Hausdorff distance at most δ from its offset. This would produce a centered ball in the compact cluster set, which is closed as the intersection of the Hausdorff closures of the tails. That contradicts the preceding paragraph.

For this δ, use angular Fourier tests
$$ c_{k,\psi}(A)=\int_A\psi(|x|)e^{ik\arg(x)}\,dx,\qquad k\ge1,\quad |\psi|\le1,$$
where it suffices to use indicators of rational radial intervals for ψ. A nonradial set modulo null sets has a nonzero such test: if all were zero, Fourier uniqueness in the angular variable at almost every radius would make its indicator radial. Each test is L¹ continuous. Compactness of the offset cluster family therefore gives finitely many tests and a constant c>0 such that some one has modulus at least c on every sufficiently late $A_{n-1}=K_{n-1}^\delta$. This also follows by taking a finite cover of that compact family by open neighborhoods with a lower test bound, since every subsequence of offsets has a further subsequence from a Hausdorff cluster point.

Let $\mathcal R_n$ denote reflection in $u_n^\perp$. The set $A_{n-1}$ is invariant under $\mathcal R_{n-1}$, and $S_{u_n}A_{n-1}$ is invariant under $\mathcal R_n$. The product $\mathcal R_n\mathcal R_{n-1}$ is the rotation by $2\alpha_n$, whence
$$
 2|\sin(k\alpha_n)|\,|c_{k,\psi}(A_{n-1})|
 \le |A_{n-1}\triangle \mathcal R_n A_{n-1}|
 \le 2|A_{n-1}\triangle S_{u_n} A_{n-1}|.
 \tag{2}$$
By §2(i),(ii) the squared last term is bounded by a constant times the total step drop $\mathcal E(A_{n-1})-\mathcal E(K_n^\delta)$. This is summable. Let m be the least common multiple of the finitely many witness frequencies. For any witness k, $|\sin(m\alpha)|\le(m/k)|\sin(k\alpha)|$. Use at each n whichever test has modulus ≥c. Equation (2) proves $\sum_n\sin^2(m\alpha_n)<\infty$. In particular, if no such m exists, every compact initial K rounds.

If the sum is finite, the residual angle $\epsilon_n$ modulo $\pi/m$ satisfies $|\epsilon_n|\le \pi/(2m)$ and $\sin^2(m\alpha_n)=\sin^2(m\epsilon_n)$, so $\sum \epsilon_n^2<\infty$. Set $\omega_1=0$, $\omega_n=-\sum_{j=2}^n\epsilon_j$, and $L_n=R_{\omega_n}K_n$, where $R_\omega$ rotates by ω. By rotation equivariance,
$$ L_n=S_{v_n} R_{-\epsilon_n} L_{n-1},\qquad v_n=R_{\omega_n}u_n. \tag{3}$$
The angles $\theta_n+\omega_n$ differ successively by multiples of $\pi/m$, so $v_n$ belongs to a fixed finite family. This reduction depends on the directions only: whenever there is an m with the sum condition, choose the least one, with no reference to K. We next prove convergence for (3).

## 4. Quadratic test stability under a small rotation followed by Steiner

A nonnegative function is called Steiner invariant in direction v when its fibres along v are even and nonincreasing away from zero (up to null sets), equivalently its positive superlevels are Steiner invariant up to null sets. For any bounded measurable A with $1_A$ invariant in each direction of a specified finite set F, and for every accuracy η>0, there is a nonnegative continuous compactly supported φ with $\|\phi-1_A\|_1<\eta$ and
$$\|S_v R_\epsilon\phi-\phi\|_1\le C_\phi |\epsilon|^2
 \quad(v\in F,\ |\epsilon|\text{ sufficiently small}).\tag{4}$$
Here the symmetrizations of functions are the equimeasurable decreasing rearrangements on each fibre. They are nonexpansive in L¹ by layer cake and the analogous set contraction, and in L∞ by monotonicity applied to positive level sets with the threshold shifted by the sup error.

To prove (4), convolve $1_A$ with a smooth nonnegative radial nonincreasing compactly supported approximate identity to get f. It is still Steiner invariant in every indicated direction. In the coordinates (y,t) with fibre coordinate t, the fibre of the convolution is the integral over y' of the convolutions in t of the respective two fibres. Each is even nonincreasing away from zero, as follows by writing both functions as superpositions of centered intervals and using the monotonicity of interval overlap in the offset. The integral preserves this property. Choose $R_0$ exceeding the radius of the support of f and add a small radial term:
$$ g(y,t)= f(y,t)+b(R_0^2-y^2-t^2),\qquad \phi=g_+,\quad b>0. $$
Then φ still approximates $1_A$ as closely as desired in L¹, since the positive part vanishes outside $B_{R_0}$ and differs from f by at most $b R_0^2$ inside. The function g is smooth, even in t, and $g_t/t\le-2b$ for $t\ne0$, with smooth extension at zero; smoothness of that quotient follows by integrating $g_{tt}$ along a vertical segment. The radial term is unchanged by rotating.

In these coordinates write $R_\epsilon g=g+\epsilon Df+O(\epsilon^2)$ uniformly, with D the planar rotation generator (one sign convention gives $Df=t f_y-y f_t$). The function $Df$ is smooth, odd in t and compactly supported. Thus $s(y,t)=Df(y,t)/g_t(y,t)$ extends to a smooth **even** function in t by dividing both numerator and denominator by t, and s and its first fibre derivative are bounded. Use the increasing change of fibre coordinate $\Psi_y(t)=t+\epsilon s(y,t)$ for small enough ε. Uniform Taylor estimates give $R_\epsilon g(y,t)=g(y,\Psi_y(t))+O(\epsilon^2)$ because $\epsilon s g_t=\epsilon Df$ and g has bounded Hessian. The positive-part operation is 1-Lipschitz.

For any positive level, the preimage under $\Psi_y$ of the centered interval $[-a,a]$ for g is a single interval whose length differs from $2a$ by $O(\epsilon^2)$, uniformly over y and the level. Indeed
$$\Psi_y^{-1}(z)=z-\epsilon s(y,z)+O(\epsilon^2)$$
by the bounded fibre derivative, and the shifts at $z=a,-a$ cancel to first order by evenness of s. Empty levels stay empty. Therefore the Steiner rearrangement of $(g(y,\Psi_y(t)))_+$ differs from φ in supremum norm by $O(\epsilon^2)$: each rearranged positive-level radius differs by $O(\epsilon^2)$, sandwiching the profile by that of φ with its radial fibre argument shifted this much inward or outward, and φ is Lipschitz. Combining with L∞ contraction after the Taylor estimate proves that sup bound also for $S_v R_\epsilon\phi$. Its support is uniformly bounded (rotation and Steiner preserve a bounding centered disk), so (4) follows in L¹. For finite F take the largest of the constants. This construction does not require the original A to have any boundary regularity.

## 5. A finite alphabet with square-summable rotations

Consider any process in (3) from a compact L_1, with $v_n$ in a fixed finite set and $\sum_n\epsilon_n^2<\infty$. Discard an initial segment so that every remaining direction is recurrent. Fix a Hausdorff convergent subsequence $L_{n_j}\to L$. Among the permutations of the finite directions given by their first appearances **strictly after** $n_j$, pass to a subsequence with the same ordering $v^{(1)},\ldots,v^{(q)}$. We prove that $A=L^\delta$ is Steiner invariant in every one of these directions, for each fixed δ>0.

Write $A_t=L_t^\delta$. The inclusion $A_t\subset S_{v_t}R_{-\epsilon_t}A_{t-1}$ gives a nonnegative, summable volume loss $|A_{t-1}|-|A_t|$, and $\mathcal E(A_t)$ decreases since rotations preserve energy. Whenever $A_{t_j-1}\to A$ in L¹, $v_{t_j}=v$ and $t_j\to\infty$, rotation continuity gives $R_{-\epsilon_{t_j}}A_{t_j-1}\to A$. Its discrepancy from $S_v R_{-\epsilon_{t_j}}A_{t_j-1}$ tends to zero by (1) applied to the rotated offset, because the energy drop in the full next step bounds the drop of the rearrangement alone and tends to zero. Thus $S_v A=A$ a.e. This proves the first direction, which occurs at $n_j+1$.

For the induction step assume A invariant under the preceding directions. Approximate $1_A$ within η by a φ from (4) for those directions. On each intervening step using one of them, the inclusion, L¹ nonexpansiveness for functions, rotation invariance of the norm, and (4) give
$$
 \|1_{A_t}-\phi\|_1\le
 \|1_{A_{t-1}}-\phi\|_1+C_\phi\epsilon_t^2+|A_{t-1}|-|A_t|. \tag{5}
$$
All intervening steps before the first next direction after $n_j$ use only the preceding directions. The two tail sums in (5) vanish as $n_j\to\infty$, with φ fixed. And $A_{n_j}\to A$ by the offset limit. Thus limsup of the distance to A just before the new direction is at most $2\eta$. Since η is arbitrary, this is zero, proving invariance in the new direction by the previous paragraph. Repeat for all directions. Finally use (5) with the full alphabet to get $A_t\to A$ along the whole sequence: start at arbitrarily late $n_j$ and bound the entire subsequent tail, then send η down to zero.

This proves L¹ convergence of every positive offset to the corresponding offset of L. It implies Hausdorff convergence of $L_t$ to L: any other Hausdorff cluster point has the same offsets almost everywhere by §2(iii), and a point in one compact set at positive distance from the other gives a ball witness distinguishing their small offsets. As in §2(iii), volume of L is the original preserved volume, and convergence in symmetric difference of the original sets follows by using $|L_t\setminus L|\le |L_t^\delta\setminus L^\delta|+|L^\delta\setminus L|$ and then letting δ↓0. For exact set invariance of the limit, fix a recurrent direction. Each positive offset of L is invariant almost everywhere and is the closure of its interior. Approximate any point of the offset by interior points over fibres where the almost-everywhere rearrangement identity holds. Closedness then shows that the whole segment from minus to plus its absolute fibre coordinate lies in the same fibre. Hence every offset is exactly invariant, and the same is true of their nested intersection L. This completes the proof of the theorem.

## 6. Prior and scope

The exact question is [Bianchi–Burchard–Gronchi–Volčič (2012), Open Problem 6.2](https://arxiv.org/pdf/1206.2041#page=11). Their Theorem 2.2 proves convergence in shape with a single square-summable angular drift (in arbitrary dimension), and their Theorem 6.1 extends [Klain's finite-direction theorem](https://faculty.uml.edu/dklain/Klain-steiner-finite.pdf) to compact sets without drift. We use the first-occurrence induction of that finite-direction proof, but the second-order test estimate makes it valid with square-summable rotational errors, and the angular Fourier detector reduces every planar nonrounding process to that case. [Ulivelli, arXiv:2611.21167, Theorem 1.1](https://arxiv.org/abs/2611.21167), posted 16 November 2026, already proves shape convergence for convex bodies in every dimension with a common sequence of rotations. The new conclusions here concern arbitrary compact starting sets in the plane and the explicit criterion and directions-only angle correction; the convex shape-convergence result itself is prior. Focused primary searches found no exact prior for these two planar conclusions. The angular reflection-product argument is specific to the plane and does not resolve the unrestricted higher-dimensional question or the distinct convex-to-compact question 6.3.
