# Moving recurrence for compact extensions of partially rigid bases

Research draft, 17 December 2026. Independent proof audit passed; final priority checking remains separate. A nonalgebraic enlargement of the pair case of the compact-rigid-extension theorem, separate from the compact-affine theorem. It does not assert multiple moving returns for an arbitrary partially rigid base.

**Theorem.** Let $(Y,\nu,S)$ be an ergodic invertible standard probability system. Suppose there are $\gamma>0$ and positive times $b_i\to\infty$ such that
\[
        \liminf_i \nu(B\cap S^{-b_i}B)\ge\gamma\,\nu(B)
                \qquad\text{for every measurable }B\subseteq Y .
                                                                    \tag{1}
\]
Let $G$ be a compact metrizable group with Haar probability $m$, $a:Y\to G$ measurable, and on $X=Y\times G$ let $\mu=\nu\times m$ and $T(y,z)=(Sy,a(y)z)$. For every measurable $f:X\to M$ with $M$ compact metric, every $\Delta^*$ subset $\mathcal R$ of the positive integers, and arbitrary starts $n_k\in\mathbb Z$ indexed by $k\in\mathcal R$,
\[
   \liminf_{\mathcal R\ni k\to\infty}
       d_M\bigl(f(T^{n_k}x),f(T^{n_k+k}x)\bigr)=0
                   \quad\text{for }\mu\text{-almost every }x .
\]
Here $\Delta^*$ means meeting the positive difference set of every infinite subset of the positive integers. This includes all positive gaps, any measurable factor (pull observables back), and compact homogeneous-space quotient extensions. The extension need not be partially rigid or ergodic. Taking $G$ trivial gives the result for every ergodic partially rigid system. If one already restricts to gaps which themselves are a partial-rigidity sequence for the entire system, the same proof with trivial $G$ and no pairing gives the statement along those gaps.

## 1. Find simultaneous long base matches and fiber matches

Realize the standard Borel base as a Borel subset of a compact metric space, with ambient metric $d_Y$. On $G$ choose a compatible bi-invariant metric $d_G$. Fix the desired product endpoint width $\epsilon>0$. Choose a ball $C$ about $1$ in $G$ of radius $r<\epsilon/3$, Haar probability $p>0$, and put
\[
          \kappa(g)=\int_G {\bf1}_C(z){\bf1}_C(gz)\,dm(z).
\]
It is nonnegative, bounded by $p$, continuous by translation continuity in $L^1$, conjugation invariant, and zero when $d_G(g,1)>2r$.

For each integer $L\to\infty$ choose a finite measurable partition $\mathcal P_L$ of $Y$ whose atoms have both $d_Y$ diameter $<\epsilon$ and $a$-image diameter $<\eta_L$, with $\eta_L\downarrow0$. This uses finite covers by small ambient balls in the two compact targets; no continuity of $a$ is needed. Write
\[
 J_k(y)={\bf1}_{\{\mathcal P_L(y)=\mathcal P_L(S^ky)\}},\qquad
 B_k^L=\{y:J_k(S^j y)=1\text{ for }0\le j<L\}.
\]
The event $B_b^L$ is the equality event for the finite joined partition $\bigvee_{j=0}^{L-1}S^{-j}\mathcal P_L$ at displacement $b$. By (1), for each fixed $L$ it has measure at least $\gamma/2$ at every sufficiently late original rigidity time.

If restricting gaps to $\mathcal R$, first choose an infinite subsequence of the original $b_i$ all of whose positive pairwise differences are in $\mathcal R$: infinite Ramsey on the two-coloring of pairs by whether the difference lies in $\mathcal R$ yields a homogeneous subsequence, necessarily the $\mathcal R$ color. This thinning keeps (1). For a fixed $L$ take $N$ sufficiently late such times $b_1,\ldots,b_N$, pairwise so far apart that the selected positive difference will exceed any prescribed previous cutoff. Take a fixed integer $N\ge8/(\gamma^2p)$. On the extension define
\[
       F_i(y,z)={\bf1}_{B_{b_i}^L}(y)\,
                {\bf1}_C\bigl(\mathrm{fiber}(T^{b_i}(y,z))\bigr).
\]
Each integral is at least $\gamma p/2$, and each square integral is at most $p$. Hence the squared $L^2$ norm of the average of these functions is at least $\gamma^2p^2/4$, while its diagonal contribution is at most $p/N$. Some pair $i<j$ has intersection integral at least $\gamma^2p^2/8=:c>0$. Shift by $T^{b_i}$ and write $k=b_j-b_i$. In this intersection the two observed base blocks both agree with the original base block, so they agree with each other for length $L$. The two shifted fibers are in $C$. Thus, writing $a_k(y)=a(S^{k-1}y)\cdots a(y)$,
\[
              \int_{B_k^L}\kappa(a_k(y))\,d\nu(y)\ge c.              \tag{2}
\]
The selected $k=k(L)\in\mathcal R$ can increase with $L$. The lower bound is independent of the block length, mesh size, and number of atoms.

## 2. A long run, not its starting site, gives near invariance

Let $E_k^L$ consist of all times lying in a run of at least $L$ consecutive ones in the bi-infinite process $J_k(S^j y)$, including infinite runs. Formally it is $\bigcup_{i=0}^{L-1}S^i B_k^L$. It contains $B_k^L$ and is contained in $\{J_k=1\}$. Define a start of such a run by $A_k^L=E_k^L\setminus S E_k^L$. The sets $S^iA_k^L$, $0\le i<L$, are disjoint and inside $E_k^L$, because a run has only one first point and that run lasts at least $L$. Therefore $\nu(A_k^L)\le1/L$ and
\[
                     \nu(E_k^L\triangle S^{-1}E_k^L)\le2/L.        \tag{3}
\]
This covers infinite runs too, which give no start on their infinite side.

Set $h_L(y)={\bf1}_{E_k^L}(y)\kappa(a_k(y))$, with the selected $k=k(L)$. Its mean $c_L$ is at least $c$ by (2). On $E_k^L$ the two values $a(S^k y),a(y)$ are within $\eta_L$ since $J_k(y)=1$. By
\[
            a_k(S y)=a(S^k y)a_k(y)a(y)^{-1}
\]
and conjugation invariance of $\kappa$, on $E_k^L\cap S^{-1}E_k^L$ the two $\kappa$ values differ by at most its modulus of continuity at $\eta_L$. Use (3) on the other points. Thus
\(\|h_L\circ S-h_L\|_1\le 2p/L+\omega_\kappa(\eta_L)\to0\).
The normalized $g_L=h_L/c_L$ have integral one and uniformly bounded sup norm. Their integrals against an arbitrary fixed $u\in L^1(\nu)$ at moving starts tend to $\int u$ uniformly over all signed starts:
\[
       \sup_n\left|\int u(y)g_L(S^ny)\,d\nu(y)-\int u\,d\nu\right|
                   \longrightarrow0.                              \tag{4}
\]
Indeed for a bounded coboundary the error is bounded by the sup norm of its defining function times $\|g_L\circ S-g_L\|_1$. Bounded coboundaries span a dense subspace of mean-zero $L^1$ by duality and ergodicity; use the uniform sup bound for approximation.

At the two extension endpoints $T^n(y,z),T^{n+k}(y,z)$, the nonzero part of $g_L(S^ny)$ gives base distance $<\epsilon$ and group distance at most $2r$. Formula (4) applies for every joint starting weight $w(y,z)$ by first integrating that weight in $z$ against Haar. The normalized kernel is independently strongly controlled for each fixed weight, which is enough here; no pointwise or rate-uniform assertion in the weight is used.

## 3. Observable transfer

For a fixed tolerance and a positive-measure starting set $D$, take a compact Lusin set $K_0$ for $f$ so that $\mu(X\setminus K_0)<\mu(D)/4$. Choose $\epsilon$ small enough that two product endpoints in $K_0$ at the indicated distances have observable distance below the tolerance (take the maximum product metric). Apply (4) to $1_D$ as joint weight, giving $\mu(D)+o(1)$. The bad-first-endpoint cost is at most $\mu(X\setminus K_0)+o(1)$ by shifting the start to zero and using the joint bad-set indicator as weight. The bad-second-endpoint cost gives the same estimate, using the start $-k(L)$ after shifting. A positive mass remains, contradicting eventual avoidance on $D$. Take a countable sequence of tolerances.

For the last claimed statement when a partial-rigidity sequence for the whole system is supplied as the permitted gaps, take $G$ trivial. The joined partition estimate gives $\nu(B_k^L)\ge\gamma/2$ directly at sufficiently late supplied times. Choose those successive times; §§2–3 apply unchanged, including arbitrary starts. No Ramsey thinning or second moment is needed for this particular variant.

Context: partial rigidity in form (1) is standard, e.g. [*On partial rigidity of S-adic subshifts*](https://www.cambridge.org/core/journals/ergodic-theory-and-dynamical-systems/article/on-partial-rigidity-of-mathcal-sadic-subshifts/708DA3CAF811FAEE4E4EBCC2AD9B6FAE). The target is Boshernitzan's Problem 6.1 in [*On two recurrence problems*](https://arxiv.org/abs/0902.3931), Fundamenta Mathematicae **206** (2009), 113–138. The compact-rigid companion used a fiber ball and asymptotically invariant conjugation kernel but required genuine rigidity of the base to select gaps. Here a pair of finite-block return events supplies the required positive density of long matching runs; trimming to their interior on both orientations avoids the loss of invariance when the base is only partially rigid. No exact prior came up in the targeted search. Only the pair question is asserted for this larger class; the all-IP* and multiple-endpoint conclusions of the rigid companion are not imported here.
