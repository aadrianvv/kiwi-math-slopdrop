# A shy reflected Brownian coupling with no shy rigid symmetry

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r346.md). This is not peer review or formal verification.

## Statement

There is a bounded connected open set $D\subset\mathbb R^5$ with smooth boundary such that:

1. Two normally reflected Brownian motions in $\overline D$, co-adapted in a common filtration and started at deterministic points, can be kept a deterministic positive Euclidean distance apart for all time almost surely.
2. Every rigid motion preserving $D$ has a fixed point in $D$. No two reflected Brownian motions on this domain linked by one fixed deterministic state map $Y_t=f(X_t)$ can be shy, even without requiring co-adaptation. As usual this covers measurable maps, and it also covers arbitrary maps when the relation holds almost everywhere under a coupling law on path space.

This disproves [Bramson, Burdzy and Kendall, *Annals of Probability* 41 (2013), 744–784, §5.3, Conjecture 2](https://arxiv.org/pdf/1007.3199#page=40) and answers [Burdzy and Kendall's Problem 7](https://sites.math.washington.edu/~burdzy/open_mathjax.php) negatively. The published conjecture asks for the **existence** of a shy coupling realizable using a rigid-motion symmetry, not that every shy coupling must be given by a symmetry. Here the coupling uses more than one symmetry, switched at random times. We exclude every possible shy coupling from a **single fixed** symmetry, and even every fixed deterministic state relation, rather than merely showing that this particular switching rule is not rigid. [Benjamini, Burdzy and Chen, Example 3.9](https://link.springer.com/content/pdf/10.1007/s00440-006-0008-3.pdf#page=18) is the earlier metric-graph antecedent, not a domain with ordinary Euclidean normal reflection.

## 1. The domain

Use the five-dimensional Euclidean space $V$ of real symmetric trace-zero $3\times3$ matrices with Frobenius inner product. Write
$$
 M=\{uu^\top-I/3:\ u\in S^2\},\qquad
 r=1/8,\qquad D=\{x\in V:\ \operatorname{dist}(x,M)<r\}.
$$
This bounded open set is path connected, being a union of balls centered on the path connected set $M$. Its closure is the corresponding closed tube. For $R\in SO(3)$ write $T_R x=RxR^\top$. Each $T_R$ is orthogonal on $V$ and preserves $D$.

At any point of the closed tube, the largest eigenvalue is simple, separated from the second by at least $1-2r$, by the operator-norm bound on perturbations of an element of $M$. Denote its rank-one orthogonal projector by $P(x)$. It is smooth in a neighborhood of the closed tube, and the unique nearest point of $M$ is $P(x)-I/3$: indeed we need only maximize $u^\top x u$. Squared distance to $M$ has gradient $2(x-P(x)+I/3)$ there, nonzero at distance $r$. In particular the boundary is smooth. We have
$$ P(T_R x)=R P(x)R^\top . $$
The lower two eigenvalues need not be distinct. In particular **all** of $M$ lies in the interior.

## 2. A switching rule

For $x\in\overline D$ and $R\in SO(3)$ put
$$
 m(x,R)=\operatorname{tr}(P(x)R)=u^\top R u,\qquad P(x)=uu^\top .
$$
For each fixed $R$ this is a continuous function of $x$. A rotation through angle $\theta$ gives
$$
 m(x,R)\ \ge\ \cos\theta=(\operatorname{tr}R-1)/2.
 \tag{1}
$$
This follows by decomposing $u$ along the axis and its orthogonal plane.

Suppose $m(x,R)=1/3$. Complete $u$ to an orthonormal eigenbasis $u,v,w$ of $x$. The two half-turns $S_v=2vv^\top-I$, $S_w=2ww^\top-I$ lie in $SO(3)$ and commute with $x$. Since $S_v+S_w=-2uu^\top$,
$$
 \tfrac12\big(\operatorname{tr}(RS_v)+\operatorname{tr}(RS_w)\big)=-1/3.
$$
Choose $S$ from these two to maximize the trace of $RS$ and put $R'=RS$. Then
$$
 T_{R'}x=T_Rx,\qquad
 m(x,R')=-1/3,\qquad \operatorname{tr}R'\ge-1/3.
 \tag{2}
$$
The choices can be Borel, for instance by sorting eigenvalues, applying Gram–Schmidt to the coordinate vectors projected into each eigenspace and skipping zero residuals, and taking the first maximizer. In particular (2) also works on the repeated-eigenvalue stratum.

Let $X$ be normally reflected Brownian motion in $\overline D$, starting at $x_0=e_1e_1^\top-I/3$. Use initially a quarter-turn $R_0$ around $e_2$, so $m(x_0,R_0)=0$ and $\operatorname{tr}R_0=1$. While using $R_j$, set
$$
 Y_t=T_{R_j}X_t.
$$
Starting at $\tau_0=0$, let $\tau_{j+1}$ be the first subsequent time at which $m(X_t,R_j)=1/3$. If this is infinite, continue with $R_j$ forever. Otherwise use (2) at that time to obtain $R_{j+1}$. These are stopping times and $R_j$ is known at $\tau_j$. At a switch the two formulas for $Y$ agree.

There is no finite accumulation of switches. Between any two consecutive switches $m(X_t,R_j)$ has to move from $-1/3$ to $1/3$ with $R_j$ fixed. The difference is bounded in absolute value by $\sqrt3$ times the change of $P(X_t)$ in Frobenius norm. This is incompatible with arbitrarily short such intervals on a compact time interval, by uniform continuity of the path $P(X_t)$.

By (1), (2) and the upper stopping threshold, $-2/3\le m(X_t,R_j)\le1/3$ throughout every interval. Thus
$$
 \|P(X_t)-P(Y_t)\|_F^2
   =2(1-m(X_t,R_j)^2)\ge 10/9,
$$
and taking account of the two tube radii gives
$$
 \boxed{\quad \|X_t-Y_t\|_F\ge\sqrt{10}/3-1/4>0\quad(t\ge0).\quad}
$$
This controls actual matrix distance, not just a distance between choices of eigenframes.

## 3. Brownian marginals

In the usual Skorokhod decomposition write
$$
 dX_t=dB_t+\nu(X_t)\,dL_t
$$
where $B$ is a standard Brownian motion in $V$, $\nu$ is the inward unit normal, and $L$ is continuous, nondecreasing and supported on boundary times in the sense of its increments. In the common filtration use the predictable orthogonal integrand $H_t=T_{R_j}$ on $(\tau_j,\tau_{j+1}]$. By adding the decompositions on the successive intervals and using (2) at their junctions,
$$
 Y_t=Y_0+\int_0^t H_s\,dB_s+\int_0^t\nu(Y_s)\,dL_s .
$$
Here $T_R$ takes inward normals to inward normals, and $Y$ and $X$ have the same boundary times. The stochastic integral is a Brownian motion in the same filtration by Lévy's characterization. Thus $Y$ is also a normally reflected Brownian motion. Equivalently, by well-posedness on the smooth compact domain, both processes have their own reflected Brownian transition law even conditional on the common past. No eigenvalue SDE or avoidance of an eigenvalue collision is required.

## 4. Every rigid symmetry has an interior fixed point

The centroid of $D$ is zero: it is fixed by all $T_R$, and a symmetric matrix fixed by all rotations is scalar, hence zero in $V$. Consequently any rigid-motion symmetry is a linear orthogonal transformation $A$ of $V$.

The closed convex hull of $\overline D$ is
$$
 K+\overline B_r,\qquad
 K=\operatorname{conv}(M)
 =\{H-I/3:\ H\succeq 0,\ \operatorname{tr}H=1\}.
$$
The last equality follows from spectral decomposition. Since $A$ preserves the ball and the sum, subtracting $r\|\cdot\|$ from the support functions proves $AK=K$. The extreme points of $K$ are precisely $M$: rank larger than one permits a small transfer between positive eigenvalues, and a rank-one positive semidefinite matrix has only its own rank-one support in any positive decomposition. It follows that $AM=M$.

For completeness classify these orthogonal actions. Since
$$
 \langle uu^\top-I/3,vv^\top-I/3\rangle=(u^\top v)^2-1/3,
$$
the images of the three coordinate lines are mutually orthogonal lines. After composing with an orthogonal conjugation we may suppose that $A$ fixes the three centered coordinate projectors. For each $i<j$, the image line of $(e_i+e_j)/\sqrt2$ then has squared coordinates $1/2,1/2$ in positions $i,j$ and zero elsewhere. By linearity $A$ acts on $e_ie_j^\top+e_je_i^\top$ by some sign $\epsilon_{ij}$. Applying $A$ to the centered projector on $(1,1,1)/\sqrt3$ shows $\epsilon_{12}\epsilon_{13}\epsilon_{23}=1$. Therefore $\epsilon_{ij}=s_i s_j$ for three signs $s_i$, and $A$ is conjugation by the diagonal sign matrix after the initial change of basis. Undoing that change, every symmetry is conjugation by some $Q\in O(3)$, equivalently by $Q$ or $-Q$ in $SO(3)$. Its axis gives a fixed point in $M$.

Reflected Brownian motion on this compact connected smooth domain visits every nonempty interior open ball almost surely, by the strictly positive continuous heat kernel at any fixed positive time and compactness (or by ergodicity). Hence for a fixed rigid motion $A$ preserving $D$, almost surely $\inf_{t\ge0}\|X_t-AX_t\|_F=0$. This already disproves the published rigid-motion conjecture.

## 5. Deterministic state maps do not help

We include the argument to address Problem 7 even when the map $f$ is not assumed to be a rigid motion or continuous. Once a disjointness-preserving isomorphism intertwining the Neumann semigroup is available, its rigid form is known; see [Arendt and Kennedy, Theorem 6.6](https://ems.press/content/serial-article-files/33839#page=36). We derive the intertwiner from the coupling and give a direct proof of the required special case. The following reasoning works on any bounded connected smooth Euclidean domain $\Omega$. We first consider a measurable state map and then remove even this hypothesis for a coupling law on path space.

Let $\pi$ be normalized volume, and let $P_t$ be the normally reflected Brownian semigroup on $\overline\Omega$. We use standard facts of the Neumann heat equation on a smooth compact domain: $P_t$ is self-adjoint on $L^2(\pi)$, has continuous heat kernel at $t>0$, smooths in the interior, and is strongly continuous on $C(\overline\Omega)$. It is compact for positive time, with an orthonormal basis of Neumann eigenfunctions and finite-dimensional generator eigenspaces. Its transition laws converge in total variation to $\pi$; this also follows from the spectral gap after smoothing for one unit of time.

Suppose two reflected Brownian motions satisfy $Y_t=f(X_t)$ almost surely for each $t$. Taking laws as $t\to\infty$ gives $f_\#\pi=\pi$ by total variation convergence. Thus $U g=g\circ f$ is an isometry of $L^2(\pi)$ into itself. Taking the two-time laws at $t,t+s$ and letting $t\to\infty$ gives
$$
 U^*P_s U=P_s\qquad(s>0).
$$
Indeed, the two stationary pair laws are obtained in total variation from the respective initial-time distributions at time $t$ by a fixed Markov kernel, and the original pair laws are related by $f\times f$. For any $g\in L^2(\pi)$,
$$
 \|P_sUg\|_2^2=\langle g,U^*P_{2s}Ug\rangle=\|P_sg\|_2^2
             =\|UU^*P_sUg\|_2^2.
$$
Since $UU^*$ is an orthogonal projection, $P_s U=U P_s$. The isometry $U$ therefore maps each finite-dimensional Neumann eigenspace onto itself, and is onto $L^2(\pi)$.

For $g$ continuous, $UP_s g=P_s Ug$ has a continuous version. These versions converge uniformly as $s\downarrow0$, since $\pi$ has full support, $U$ preserves essential suprema of absolute values and $P_s g\to g$ uniformly. Applied to the coordinate functions, this gives a continuous version $F$ of $f$ taking values in $\overline\Omega$. It is onto by compactness and $F_\#\pi=\pi$. To see injectivity, if $F(x)=F(y)$ then $P_sUg=UP_sg$ has equal values at $x,y$ for each $g\in L^2$ and $s>0$ (use continuous representatives on both sides). By surjectivity of $U$, $P_s h$ has equal values there for every continuous $h$; letting $s\downarrow0$ gives $x=y$. Thus $F$ is a homeomorphism of the closure, and $F(\Omega)=\Omega$ by invariance of domain applied to both directions.

The commutation with $P_t$ implies commutation with the generator $\Delta_N/2$ and all its powers on their domains. If $\phi\in C_c^\infty(\Omega)$, it belongs to all those domains. Consequently $\phi\circ F$ is smooth in the interior by interior elliptic regularity and Sobolev embedding, and
$$
 \Delta(\phi\circ F)=(\Delta\phi)\circ F.
$$
Taking $\phi$ equal locally to coordinate functions and their products around the image of any interior point gives $\Delta F_i=0$ and $\nabla F_i\cdot\nabla F_j=\delta_{ij}$ in the interior. Taking the Laplacian of $|\nabla F_i|^2=1$ gives $2\|\nabla^2 F_i\|_F^2=0$. Hence on the connected domain $F$ is an affine rigid motion preserving $\Omega$.

At all positive rational times the law of $X_t$ is absolutely continuous, so almost surely $Y_t=F(X_t)$ simultaneously at those times, and then at every time by continuity. Section 4 excludes shyness for this pair when $\Omega=D$.

**Path-space interpretation with an arbitrary map.** Suppose instead that $f$ is not assumed measurable, and a probability law on pairs of continuous paths satisfies $Y_t=f(X_t)$ simultaneously for all $t\ge0$ almost everywhere, as in the [Left to Solve statement of the problem](https://lefttosolve.com/p/burdzy-kendall-shy-couplings-rigid). Take a conull Borel subset on which the relation holds. By inner regularity on this Polish space it contains countably many compact subsets whose union is conull. Project each such compact subset by $(X,Y)\mapsto(X_1,Y_1)$. The resulting compact set lies in the graph of $f$, so $f$ is continuous on the compact projection to its first coordinate: the projecting continuous bijection from a compact set to that projection is a homeomorphism. The union of these first-coordinate projections is Borel and has full volume because the time-one heat kernel is strictly positive in the interior. On this union $f$ agrees with a Borel map defined on the whole state space, by patching the compact restrictions and extending by a constant elsewhere. By absolute continuity at every fixed positive time, the Borel map gives the same relation almost surely for each such time. That is all the preceding argument requires.
