# The critical gradient trace inequality via signed cubical surgery

> **Verification campaign (2026-12):** VERIFIED (internal proof review, not peer review or formal verification) — [report](../../../review/reports/r226.md)

## 1. Statement

Let $d\ge2$, $n=d-1$, and $K:\mathbb R^d\setminus\{0\}\to\mathbb R^d$ be smooth and positively homogeneous of degree $-n$. Write $M_n(\nu)=\sup_{x,r}\nu(B(x,r))/r^n$ for a positive Radon measure $\nu$.

**Theorem.** The following estimate holds uniformly over $f\in C_c^1(\mathbb R^d)$ and all such $\nu$ of finite growth,

$$
\int |K*\nabla f|\,d\nu
\le C_K M_n(\nu) \|\nabla f\|_1 \tag{1}
$$

with the scalar contraction $K*\nabla f=\sum_j K_j*\partial_j f$, if and only if

$$
\int_{S^{d-1}\cap e^\perp} K(\theta)\cdot e\,d\mathcal H^{d-2}(\theta)=0
\qquad (e\in S^{d-1}). \tag{2}
$$

## Prior work and what is new

This answers [Stolyarov, *Trace inequalities for Sobolev martingales*, Conjecture 7.19, PDF p. 29](https://ems.press/content/serial-article-files/49823#page=29) ([2022 preprint, Conjecture 1, (7.47)–(7.48)](https://arxiv.org/pdf/2211.13456v1#page=24)). The question asks about smooth compactly supported tests; we prove the bound also for $C_c^1$. This is the gradient question, not the solenoidal one discussed immediately before it. In dimension two they are related by rotation; here the argument treats all dimensions.

The key is a signed decomposition of voxel sets whose individual derivative measures have zero total vector and live on uniformly rectifiable hypersurfaces. This avoids treating an arbitrary finite-perimeter boundary as uniformly rectifiable.

**Related work.** The first-failure scale and the perimeter-decreasing fill-or-empty step in Section 3 have a close predecessor in [Naor–Young, *Vertical perimeter versus horizontal perimeter*, §8, Lemma 58 and its proof](https://annals.math.princeton.edu/wp-content/uploads/annals-v188-n1-p04-p.pdf#page=62), in the Heisenberg group. Here we use a Euclidean version and enclose the boundary of each signed piece in a quantitatively regular set. The contribution claimed is the scalar convolution trace, not the general surgery method.

A second geometric precedent is [R. Young, *Quantitative nonorientability of embedded cycles*, Theorem 1.7](https://arxiv.org/pdf/1312.0966#page=6), decomposing grid cycles modulo a fixed integer into pieces carried by uniformly rectifiable sets. A mod-two equality by itself need not preserve oriented derivatives. However, the [localized deformation proof, pp. 36–38](https://arxiv.org/pdf/1312.0966#page=36), controls the union of old and new supports locally. In codimension one this also suggests a signed argument: successive finite mod-two fillings coincide outside a ball containing the change, by connectedness of its exterior. Their signed difference has derivative on the two supports inside the ball. We make no priority claim for the idea of uniformly rectifiable pieces. The elementary codimension-one construction below directly preserves the signs, with explicit enclosing surfaces satisfying Condition B. Compare also [Spector–Stockdale–Stolyarov, Theorem 1.2 and Corollary 1.9](https://arxiv.org/pdf/2505.02053#page=2): their atomic condition uses heat-kernel size and the indicated Riesz-potential trace is for $\alpha>1$.

## 2. Necessity and parity

If (2) fails for $e$, take a box with a unit face normal to $e$ and test on the middle half of the parallel face displaced a distance $\delta$ outward, with $n$-dimensional area measure there. Use the indicator of the box mollified at scale $\delta^2$ as $f$. Its gradient norm is bounded by the perimeter. All faces but the chosen one contribute $O(1)$. For that face the contraction is, up to orientation, the integral in (2) times $\log(1/\delta)$, plus a bounded error. Indeed integrate in tangential polar coordinates over $\delta<r<1/8$: moving the kernel argument by $O(\delta)$ costs $O(\delta r^{-n-1})$ pointwise there, hence $O(1)$ in total, and the inner disk contributes $O(1)$ by separation. This contradicts (1).

Now suppose (2) holds. The odd part of $K$ obeys (2) automatically. Its even part $K_e$ is divergence-free on all of $\mathbb R^d$ in the distributional sense. To see this, take the Fourier transform with phase $e^{-ix\cdot\xi}$ after multiplying $K_e(x)$ by $e^{-\epsilon|x|}$. In polar coordinates evenness gives

$$
\int_{S^{d-1}}K_e(\theta)\frac{\epsilon}{\epsilon^2+(\xi\cdot\theta)^2}\,d\theta
\ \longrightarrow\
\frac{\pi}{|\xi|}\int_{S^{d-1}\cap\xi^\perp}K_e(\theta)\,d\mathcal H^{d-2}(\theta)
\qquad(\xi\ne0).
$$

This follows by slicing the sphere at $\theta\cdot\xi/|\xi|=s$ and the one-dimensional Poisson approximate identity. The integrals are $O(|\xi|^{-1})$ uniformly in $\epsilon$: on $|s|<1/2$ the slicing density is bounded and otherwise use the same pointwise bound on the scalar factor. Thus convergence holds in tempered distributions, with no term missed at $\xi=0$. Dotting with $\xi$ gives zero by (2). In particular $K_e*\nabla f=0$ everywhere, first for smooth tests, then by $C^1$ approximation and local integrability. This is **before** the geometric decomposition; no boundary-value assertion about even singular integrals on rough surfaces is needed. We do not discard any part of the odd kernel or any local term that differentiating it might create.

It remains to prove (1) for odd $K$.

## 3. Signed surgery

Use open cubes $Q(x,r)=x+(-r,r)^d$. A voxel set is a finite union of closed unit grid cubes, with equalities of indicators understood almost everywhere. Write $P(E;U)=|D\mathbf1_E|(U)$ and $P(E)=P(E;\mathbb R^d)$. For these sets perimeter is exactly the number of exposed faces, and $|D\mathbf1_E|=\mathcal H^n|_{\partial E}$.

**Lemma.** Every voxel set $E$ has a finite decomposition

$$
\mathbf1_E=\sum_i s_i\mathbf1_{F_i},\qquad s_i\in\{-1,1\},
$$

where each $F_i$ is a voxel set lying in a closed cube of radius $m_i$ and its boundary is contained in a compact uniformly $n$-rectifiable set $\Sigma_i$ of diameter comparable to $m_i$, with all regularity constants depending only on $d$, and

$$
\sum_i m_i^n\lesssim_d P(E). \tag{3}
$$

The result scales to any common grid mesh with the same constants.

**Proof.** Fix a large dimensional $A$ and small dimensional $\eta>0$. For a nonempty current voxel set $E$ test at all $x\in\partial E$, $s>0$ the two bounds

$$
P(E;Q(x,s))\le A s^n,\qquad
\min(|E\cap Q(x,s)|,|Q(x,s)\setminus E|)\ge\eta s^d. \tag{4}
$$

Both hold for $s\le64$ if $A,\eta$ are chosen appropriately. Indeed at least one incident unit cube of each phase meets $x$, each contributing volume $\ge\min(1,s)^d$, and only boundedly many grid faces can intersect such a cube, each contributing at most $(2s)^n$. The density bound fails for large $s$. Take the first dyadic band $[R,2R)$ containing any failure, so $R\ge64$ and both tests hold for **all** smaller radii at every boundary point. Fix a failing pair $(x,s)$ in that band and an integer grid point $y$ with $|x-y|_\infty\le1$.

We replace the phase inside a grid cube $Q=Q(y,m)$ by a constant, removing a set $F$ of occupied voxels, or filling a set $F$ of empty ones, so

$$
\mathbf1_E=\mathbf1_{E'}\pm\mathbf1_F,\qquad
m\asymp R,\qquad P(E)-P(E')\gtrsim_d R^n. \tag{5}
$$

Here $E'$ is again a finite voxel set. At a cut, all internal faces counted by $P(E;Q)$ disappear. The possible increase on the cut is bounded by the number of unit cut faces whose **interior** voxel changes label.

* If the upper test fails, take $m=3R$ and empty the cube. Its interior contains $Q(x,s)$, and the entire cut costs at most $2d(6R)^n$. Choose $A>2d\,6^n+1$.
* Otherwise let the minority phase in $Q(x,s)$ be the one having volume $<\eta s^d$. For integer radii $R/4\le m\le R/2$ replace this phase inside the cube by the other one. Summed over the candidate radii, the possible cut costs are at most $2d\eta(2R)^d$, since every counted face borders an interior minority voxel in $Q(x,s)$ and each voxel face can be counted at most once. Thus some $m$ costs $\lesssim_d\eta R^n$. For every candidate, $Q(x,R/8)\subset Q$, so the density test at $R/8$ and the relative isoperimetric inequality in a cube give
$$
P(E;Q)\ge c_d\eta^{n/d} R^n .
$$
Choose $\eta$ so small that the cut costs at most half this lower bound. This proves (5) with constants depending only on the dimension.

Take the enclosing set

$$
\Sigma=(\partial E\cap\overline Q)\cup\partial Q. \tag{6}
$$

It contains $\partial F$. We verify its uniform rectifiability below. Iterating on $E'$ terminates because the integer perimeter strictly decreases, and a finite voxel set of zero perimeter is empty. Telescoping (5) gives (3). $\square$

## 4. Geometry at a cut

We verify (6) even for grazing intersections; the cut face is retained in full whether or not its points are on the boundary of $F$. All comparability constants below are dimensional.

First, $\Sigma$ is Ahlfors regular:

$$
c\rho^n\le\mathcal H^n(\Sigma\cap B(z,\rho))\le C\rho^n
\qquad (z\in\Sigma,\ 0<\rho\le\operatorname{diam}\Sigma).
\tag{7}
$$

For the upper bound cover the cube faces directly. If $\rho<R/4$ and the ball meets the old boundary, use a cube of radius $3\rho$ centered at an old boundary point in the ball and (4); for larger $\rho$, cover $\partial E\cap\overline Q$ by boundedly many cubes of radius $R/2$ centered on it. For the lower bound if $\operatorname{dist}(z,\partial Q)\le\rho/4$, use a face of the cube near $z$ (recall $\rho\lesssim_d m$). Otherwise $z\in\partial E$ and one can use $Q(z,c_d\rho)\subset Q\cap B(z,\rho)$ with $c_d\rho<R$. The density bound and relative isoperimetry give the lower estimate.

For the global form of the Condition B theorem, let $\widetilde\Sigma=\Sigma\cup H$ with $H$ a supporting hyperplane of a cube face. It is Ahlfors regular at all radii: add the plane for the upper bound and use it for the lower bound at centers on it or radii $\ge 2\operatorname{diam}\Sigma$, with (7) for the other scales (by monotonicity on the short intermediate range). Consequently for every ball of radius $\rho$ the volume therein within distance $\tau\rho$ of $\widetilde\Sigma$ is at most $C\tau\rho^d$, $0<\tau<1$. Indeed a maximal $\tau\rho$-separated family on the set in the doubled ball has $O(\tau^{-n})$ members by the two regularity bounds.

Every ball $B(z,\rho)$ centered on $\widetilde\Sigma$ contains two balls of radius at least $c\rho$ in different connected components of $\mathbb R^d\setminus\widetilde\Sigma$.

* If $\operatorname{dist}(z,H)\le\rho/4$, use the two sides of the plane.
* Otherwise $z\in\Sigma$ and $\rho\lesssim_d m$. If $\operatorname{dist}(z,\partial Q)\le\rho/4$, use the inside and outside of the cube. Both have volume $\gtrsim_d\rho^d$ in $B(z,3\rho/4)$, also at edges and corners, by the cube geometry and $m\gtrsim_d\rho$.
* In the remaining case use the two phases of $E$ in $Q(z,c_d\rho)\subset Q\cap B(z,\rho/2)$ with $c_d\rho<R$. Both have volume $\gtrsim_d\rho^d$ by (4). A path joining them would have to hit $\partial E$ inside $Q$ or cross $\partial Q$.

In every case the preceding tubular-volume bound with fixed small $\tau$ leaves points on the two indicated sides at distance $\ge\tau\rho$ from the set and at least $\rho/4$ from the edge of the ball. This proves Condition B. By the codimension-one Condition B theorem of David (see [David–Semmes, *Uniform rectifiability and singular sets*, Definition 2.15 and the following paragraph](https://www.numdam.org/item/AIHPC_1996__13_4_383_0.pdf#page=10)), $\widetilde\Sigma$ is uniformly rectifiable with quantitative constants.

To pass to $\Sigma$ itself use the big-pieces-of-Lipschitz-images definition. In (7), at centers within $\rho/4$ of $\partial Q$ use the face patch directly. At the other centers the ball of radius $\rho/8$ misses $H$ and there the two sets coincide. This proves the claimed uniformity of (6).

## 5. Odd kernels on an atom

Fix a voxel atom $F$ in the lemma. Write $\mu=D\mathbf1_F$, $\sigma=\mathcal H^n|_\Sigma$, $D=\operatorname{diam}\Sigma$. We have $|\mu|\le\sigma$, $\sigma(\Sigma)\lesssim D^n$ and $\mu(\mathbb R^d)=0$. Let $\chi$ be a smooth increasing cutoff from $0$ to $1$ on $[1,2]$, constant outside. Put

$$
T_\epsilon\mu(x)=\int\chi(|x-y|/\epsilon)K(x-y)\cdot d\mu(y),\qquad T_*\mu=\sup_{\epsilon>0}|T_\epsilon\mu|.
$$

We show for $M_n(\nu)=1$ that

$$
\int T_*\mu\,d\nu\lesssim D^n. \tag{8}
$$

On $\Sigma$, [Mas–Tolsa, Theorem 1.1](https://arxiv.org/pdf/1504.07035#page=2) for smooth odd kernels, applied componentwise to $d\mu/d\sigma$, yields $\|T_*\mu\|_{L^2(\sigma)}\lesssim D^{n/2}$. Indeed the $3$-variation of sharp truncations dominates their supremum since they vanish at large truncation radius, and smooth truncations are averages. Thus $\int T_*\mu\,d\sigma\lesssim D^n$, and $\nu|_\Sigma\lesssim\sigma$ by growth.

Outside $\Sigma$, put $\delta=\operatorname{dist}(x,\Sigma)$. If $\delta>2D$, zero total vector and the uniform derivative bound $C|z|^{-n-1}$ for smoothly truncated kernels give $T_*\mu(x)\lesssim D^{n+1}/\delta^{n+1}$. Integrate by annuli. If $0<\delta\le 2D$, take a closest $z\in\Sigma$. For $w\in\Sigma\cap B(z,\delta)$,

$$
|T_\epsilon\mu(x)-T_{\max(\delta,\epsilon)}\mu(w)|\lesssim1.
$$

Inside $B(x,8\delta)$ use the distance, cutoff and growth of $\sigma$. Outside, the two cutoff radii are equal or inactive there, so sum the derivative bound on annuli with displacement $\le2\delta$. Thus when $T_*\mu(x)>\lambda+C$, all of $\Sigma\cap B(z,\delta)$ has $T_*\mu>\lambda$. Select a disjoint subfamily of these balls whose sixfold enlargements cover the corresponding $x$ by the usual covering lemma. The enlarged $\nu$-masses are $\lesssim\delta^n$, dominated by a constant times the selected $\sigma$-masses by (7). The near off-surface level set therefore has $\nu$-measure $\lesssim\sigma\{T_*\mu>\lambda\}$. The near region has $\nu$-measure $O(D^n)$, so layer-cake proves (8).

## 6. Passage to the gradient

By linearity and (3), (8) gives $\int T_*(D\mathbf1_E)\,d\nu\lesssim P(E)$ for arbitrary voxel sets on any mesh. For compactly supported piecewise constant grid data $g$, apply this to the positive and negative superlevel sets and use layer-cake. The integrated perimeters equal $|Dg|(\mathbb R^d)$, by the scalar jump formula on each face. Hence

$$
\int T_*(Dg)\,d\nu\lesssim |Dg|(\mathbb R^d). \tag{9}
$$

For $f\in C_c^1$ let $g_h$ be its cube means on the mesh $h\downarrow0$. They converge in $L^1$, and

$$
|Dg_h|(\mathbb R^d)
\le \sum_{j=1}^d h^{-1}\int |f(x+h e_j)-f(x)|\,dx
\le \sqrt d\,\|\nabla f\|_1.
$$

This follows by pairing neighboring cube means and summing the face areas. Thus $Dg_h$ converge weak-star to $\nabla f\,dx$. In particular the signed atomic sums for these gradients have uniformly bounded total weighted envelope area by (3), with no choice of a limiting partition needed. For every fixed $x,\epsilon$ the smoothly truncated kernel is continuous, vanishes at infinity, and the pairings pass to the limit. Taking the supremum and Fatou in (9) gives $\int T_*(\nabla f)\,d\nu\lesssim\|\nabla f\|_1$ for the odd part. Its ordinary convolution is the pointwise limit by local integrability. Adding the identically zero even contribution proves (1). $\square$

## Reproducibility

The proof is analytic. It does not use computer calculations or a finite search.
