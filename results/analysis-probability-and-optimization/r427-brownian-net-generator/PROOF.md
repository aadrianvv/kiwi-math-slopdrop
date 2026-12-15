# An explicit generator core for the branching-coalescing point set

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r427.md). This is not peer review or formal verification.

Independent of any microscopic kinetic-model limit.

## 1. The question and the answer

[Sun–Swart, *The Brownian net*, §1.11, second question](https://arxiv.org/pdf/math/0610625#page=17) ask, among other things, for a generator or well-posed martingale problem for the branching-coalescing point set. [Swart's 2022 Banff notes, §5.1, pp. 87–88](https://www.ceremade.dauphine.fr/~toninelli/Banff_lecture_notes_Jan.pdf#page=88) specify the generator problem: give an explicit densely defined operator whose closure is the Feller generator. We give one on the full compactified state space of those notes, as well as on ordinary closed sets with the local Fell topology.

Use the standard Brownian net with diffusion variance one and extreme drifts $\pm1$. Write $\overline{\mathbb R}=[-\infty,\infty]$ and use either of the compact metrizable spaces

* $E_c=\mathcal K(\overline{\mathbb R})$, all compact subsets including the isolated empty set, with compactified Hausdorff topology;
* $E_f=\mathrm{Cl}(\mathbb R)$, closed subsets including the empty set, with local Fell topology, equivalently embedded in $E_c$ by adjoining both infinities.

On $E_c$ run the branching-coalescing point set $X$ of [Sun–Swart, Theorem 1.11](https://arxiv.org/pdf/math/0610625#page=13), including the trivial empty process. On $E_f$ retain only finite positions, starting from the stated embedding. Both give continuous-path Feller processes: the compact sets containing both infinities form a closed invariant subspace, since the two paths from spatial infinities at the fixed starting time are trivial. Write $P_t$ for the semigroup and $G$ for its generator on $C(E)$ in the sup norm, with $E$ the chosen space.

For $k\ge1$ put $W_k=\{x\in\mathbb R^k:x_1<\cdots<x_k\}$. For $a\in\{0,1\}$ let $I_a(x)$ be the interval set with indicator $a$ to the left of $x_1$, switching membership at each $x_i$. Include all finite endpoints, and include a spatial infinity exactly when the corresponding tail is selected. For $E_c$ allow all $k,a$; for $E_f$ allow just $k$ even and $a=0$ (bounded intervals). Also allow $k=0$ with the same rule: $W_0$ is a singleton of mass one, and $I_0=\varnothing$, $I_1=\overline{\mathbb R}$. For an integrable real weight $\varphi$ define
$$
          F_{k,a}[\varphi] (K)=
               \int_{W_k}\varphi(x)
                     \mathbf1_{\{K\cap I_a(x)=\varnothing\}}\,dx .
                                                                    \tag{1}
$$
All the functionals (1) are continuous. Indeed under convergence of $K$ the test at fixed $x$ is continuous if there is a miss or a hit in the interior. For discontinuity a finite endpoint in $K$ must border an interval free of $K$ on one side, and such endpoints form a countable set (endpoints of complementary intervals). A selected infinity is interior in the compactified space. This proves continuity by integration. In particular $\|F_{k,a}[\varphi]\|_\infty\le\|\varphi\|_1$.

Define
$$
         b_i=(2a-1)(-1)^{i-1},\qquad
         L^*=\tfrac12\Delta-b\cdot\nabla .
$$
Thus a left endpoint has drift $-1$ and a right endpoint $+1$. For $1\le i<k$ and $y\in W_{k-2}$ put
$$
  T_i\varphi(y)=
    \frac12\int_{y_{i-1}}^{y_i}
           (\partial_{i+1}-\partial_i)\varphi
                (y_1,\ldots,y_{i-1},z,z,y_i,\ldots,y_{k-2})\,dz ,    \tag{2}
$$
where $y_0=-\infty$, $y_{k-1}=+\infty$ and the displayed inserted pair occupies coordinates $i,i+1$.

**Theorem.** The following is a core for $G$. Take the linear span $\mathcal D$ of (1) with
$$
            \varphi(x)=e^{b\cdot x}\psi(x),\qquad
            \psi\in C_c^\infty(\mathbb R^k)
                         \text{ alternating under permutations},    \tag{3}
$$
using arbitrary scalars at level zero. On these tests the generator is
$$
 \boxed{\displaystyle
        G_0 F_{k,a}[\varphi]
             = F_{k,a}[L^*\varphi]
                   +\sum_{i=1}^{k-1} F_{k-2,a}[T_i\varphi].}        \tag{4}
$$
The right side at level zero is zero. Then $G=\overline{G_0}$, and the martingale problem for $(G_0,\mathcal D)$ is well posed among càdlàg processes for every initial law. The boundary term deletes the two colliding endpoints whether an interval disappears or two intervals unite. The operator is given without transition probabilities or a limiting prescription for its input tests.

The point-set process, its Feller property and interval duality are prior. In particular see [Swart, Banff notes, Theorem 1.5 and §5.1](https://www.ceremade.dauphine.fr/~toninelli/Banff_lecture_notes_Jan.pdf#page=17). We include the dual argument to cover rays, the endpoint conventions and the full state space. See also [Garrod–Tribe–Zaboronski, §1.3 and §2](https://arxiv.org/pdf/1605.09668#page=3) on empty-interval duality, phase factors and Pfaffian point-set distributions. The new step claimed here is the explicit **core**, including the collision flux and graph closure, not the empty-interval method.

## 2. The interval dual

Start the ordered endpoints at $x\in W_k$. Until their first collision run independent Brownian motions with respective drifts $b_i$ and variance rate one. At collision erase the pair, keeping $a$ unchanged, and continue. The surviving coordinates retain their drifts by alternation. With zero endpoints use the constant interval set prescribed above. Let $I(t)$ denote the resulting set. At deterministic $t>0$,
$$
        \mathbb P_K(X_t\cap I_a(x)=\varnothing)
                         =\mathbb P_x(K\cap I(t)=\varnothing).       \tag{5}
$$

For clarity, approximate any nonempty compactified initial state by finite subsets of the even lattice at time zero, scaled by $\epsilon$, converging in compactified Hausdorff distance. This includes initial points at infinity by using points tending to them. Use [Sun–Swart's §1 arrows](https://arxiv.org/pdf/math/0610625#page=2), independently sending left, right, or both with probabilities $(1-\epsilon)/2,(1-\epsilon)/2,\epsilon$ respectively. At step $\lfloor t/\epsilon^2\rfloor$ test emptiness on the parity sites in the scaled interval set. The forward particle sets converge there by [Sun–Swart, Proposition 8.4, (8.14)](https://arxiv.org/pdf/math/0610625#page=52): convergence of the compact path families with common start time implies convergence of the time slices even with the rounded observation time, by compactness and continuity of the paths in compactified space on bounded time intervals. At the limit no finite prescribed endpoint is occupied almost surely, by containment in the full-start point set and [Sun–Swart, Proposition 1.12](https://arxiv.org/pdf/math/0610625#page=14). Thus the forward miss probability converges, also for rays.

Backward in the arrows include a parent iff some arrow from it reaches the current target. A parent between two sites of like membership inherits that membership. At each boundary between different memberships it is included independently with probability $(1+\epsilon)/2$. Consequently boundaries placed at parity midpoints walk one unscaled unit at each step with mean $\epsilon b_i$, annihilating on meeting. This rule includes one-site components and holes: the boundaries cannot pass each other without meeting. The selected tails at infinity do not change. The backward construction gives exactly the same miss event at time zero.

By the invariance principle these finite boundary systems converge to the stated annihilating Brownian motions. To detail the collision step, use independent drivers before erasure. No two distinct pair collisions occur simultaneously, since two independent linear differences in the sense of rank form a nondegenerate planar Brownian motion with drift and do not hit a prescribed point. The first unrestricted meeting difference crosses zero immediately after its first hit, and the lattice differences cannot change sign before a hit. This gives convergence of the first collision time and pair under almost sure path convergence on bounded intervals, with no collision exactly at the prescribed terminal time almost surely. Repeat for the finitely many erasures. Each surviving coordinate at the terminal time is among the unconditioned drivers' positions, hence avoids the countable set of finite complementary-interval endpoints of $K$. Thus the initial miss test converges too: misses of the compact interval set persist, and any hit not in its interior can only occur at one of those exceptional finite endpoints. This proves (5) on $E_c$; the empty start is trivial and the tests for $E_f$ ignore infinity.

Up to the first collision the interval endpoints have a killed semigroup $Q_t$ on $W_k$, with forward action on densities $Q_t^*$. For (3) it has the elementary expression
$$
      \varphi_t(x)=Q_t^*\varphi(x)
       = e^{b\cdot x-|b|^2 t/2}
                       \big(\gamma_t*\psi\big)(x),\qquad x\in W_k , \tag{6}
$$
where $\gamma_t$ is centered Gaussian with covariance $t\,\mathrm{Id}$, using the identity convolution at zero. For zero drift this follows by antisymmetric extension: paths hitting an equality face cancel by reflection swapping the two coordinates from their first collision onward, in the heat expectation of an alternating function. Equivalently the kernel is the alternating sum of permuted Gaussian kernels and is symmetric. The standard constant-drift change of measure from starting $y$ to terminal $x$ multiplies the killed kernel by $e^{b\cdot(x-y)-|b|^2t/2}$, proving (6). In particular $\|\varphi_t\|_1\le\|\varphi\|_1$, the boundary values vanish, and $\partial_t\varphi_t=L^*\varphi_t$ in $L^1$, including the right derivative at zero. The needed derivatives in (6) and their restrictions to any collision face are continuous in $t$ in $L^1$ on compact time intervals, including zero. Indeed commute derivatives onto the smooth compactly supported $\psi$ and use Gaussian tails uniform on bounded time intervals outside a larger fixed ball; the exponential factor does not prevent integrability.

## 3. The flux and the operator

The space-time first collision law from initial density $\varphi$ has on each face density
$$
                -\tfrac12\,\partial_n\varphi_s\,d\sigma\,ds,         \tag{7}
$$
with outward normal $n$ and surface measure $d\sigma$, allowing signed laws by linearity. Indeed take a smooth compactly supported function $h$ on the whole coordinate space and apply Itô's formula through the first exit time $\tau$, stopped at $t$. The expectation of $h$ at the exit, restricted to $\tau\le t$, is
$$
      \int_0^t\int_{W_k}\big(\varphi_s Lh-h L^*\varphi_s\big)\,dx\,ds,
                \qquad L=\tfrac12\Delta+b\cdot\nabla .
$$
Here one has subtracted the surviving expectation at $t$ and used (6). Integration by parts, with zero boundary values of $\varphi_s$, gives (7). Varying $h$ and $t$ determines the joint law, and intersections of faces carry no mass. On $x_i=x_{i+1}$, $n=(e_i-e_{i+1})/\sqrt2$ and surface measure is $\sqrt2\,dz\,dy$ in (2). Thus after deleting the pair, the outgoing density is precisely $T_i\varphi_s$.

The strong Markov property at first collision for the finite system, followed by (5) on the lower level, now gives
$$
       P_t F_{k,a}[\varphi]
         = F_{k,a}[\varphi_t]
                  + \sum_{i=1}^{k-1}\int_0^t
                           P_{t-s}F_{k-2,a}[T_i\varphi_s]\,ds .    \tag{8}
$$
The equality concerns endpoint systems after erasure, not a convention on membership at a random exact collision time; a collision at the deterministic terminal time has probability zero. The drift on the surviving coordinates is the lower level's $b$ because exactly two consecutive entries were removed. Level zero tests are invariant: the empty start stays empty, and a nonempty start cannot become empty.

In (8), $T_i\varphi_s\to T_i\varphi$ in $L^1$ by the face estimates after (6). Hence (1), strong continuity of $P_t$ and differentiation of (6) give (4) in sup norm. In particular the linear prescription is well defined even if tests admit more than one representation, and $G_0\subset G$.

## 4. Graph closure

First $\mathcal D$ is uniformly dense. Its uniform closure contains all (1) with $L^1$ inputs: smooth weights supported strictly inside $W_k$ are of the form (3) there by alternating extension after removing the tilt. The span with general integrable inputs is an algebra. Indeed a product tests a miss of the union, and for almost all endpoint tuples these endpoints are distinct. Partition by the finitely many possible orderings, keep the endpoints at which membership of the union changes, and integrate out the others. The remaining weights are integrable by Fubini. This includes a constant interval pattern if all endpoints disappear. The allowed types are preserved on either state space. The algebra contains constants and separates sets: surround a point belonging to one set but not the other by a small closed interval in the complement of the other, using a tail ray at infinity. Small perturbations of the finite endpoints retain the distinction and can be integrated against a nonnegative bump. Stone–Weierstrass proves the density.

Fix $\lambda>0$ and a bounded linear functional $\ell$ on $C(E)$ annihilating $(\lambda-G_0)\mathcal D$. We prove inductively in $k$ that $\ell$ annihilates every allowed (1), even for integrable inputs. This holds at level zero by invariance. Suppose it holds at all smaller levels. For $\varphi$ in (3) let $\varphi_t$ be (6). Then
$$
         h(t)=\ell(F_{k,a}[\varphi_t])
              \quad\text{satisfies}\quad h'(t)=\lambda h(t).         \tag{9}
$$
Indeed for compactly supported tests the annihilator equation in (4) reduces by induction to
$\ell(F_{k,a}[L^*\varphi])=\lambda\ell(F_{k,a}[\varphi])$. It holds for $\varphi_t$ as well: multiply the alternating factor in (6) by smooth radial cutoffs equal to one on balls of increasing radius and zero beyond twice the radius. The resulting functions have the required form, and the inputs and their $L^*$ images converge in $L^1$ by Gaussian decay. Differentiation in $L^1$ proves (9). But $|h(t)|\le\|\ell\|\,\|\varphi\|_1$ by killed contraction, hence $h(0)=0$. Approximation in $L^1$ closes the induction.

By density and Hahn–Banach the range $(\lambda-G_0)\mathcal D$ is dense. For any $f\in\operatorname{Dom}(G)$ choose $f_j\in\mathcal D$ with $(\lambda-G_0)f_j\to(\lambda-G)f$. Applying the bounded Feller resolvent gives $f_j\to f$ and thus $G_0 f_j\to Gf$. This proves the graph closure claim.

Finally the known process solves the martingale problem. Conversely the martingale identities for any càdlàg solution extend to $\operatorname{Dom}(G)$ by graph approximation. For $f$ in this domain, on $0\le s\le t$ use the tests $P_{t-s}f$: they are continuous in graph norm, differentiable in sup norm and have time derivative $-G P_{t-s}f$. The resulting time-dependent martingale identity follows by a partition of the time interval, using the frozen test on each part and passing to the limit by bounded convergence and càdlàg paths. This gives conditional expectations $P_{t-s}f(X_s)$ for $f(X_t)$ at time $s$. Extend by uniform density. These determine all finite-dimensional distributions and hence the path law, as required.
