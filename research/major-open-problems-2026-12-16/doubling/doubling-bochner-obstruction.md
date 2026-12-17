# No universal Bochner test from the incident heat gradients

**Status:** Exact obstruction to a proof method, not to volume doubling. We do not claim this inequality was conjectured. Write $P$ for the simple random walk, $Q=(I+P)/2$, $\Delta=Q-I$, and
\[
 H_f(x)=B((f(y)-f(x))_{y\sim x}).
\]
A natural nonlinear local Bochner estimate, for a degree-$d$ graph, would have some fixed integer $k\ge1$ and some $c>0$ with
\[
 H_{Q^k f}(x)+c|\Delta Q^k f(x)|^2\le Q^k H_f(x) . \tag{1}
\]
For bounded $B$ on $[-1,1]^d$, iteration and Jensen would give the heat curvature estimate $|\Delta Q^{kT}f|\lesssim T^{-1/2}$ for every 1-Lipschitz $f$, hence the desired mean displacement bound by summing over times (and second moment by bounded-increment heat martingale concentration). Indeed each term $Q^{k(T-j)}|\Delta Q^{kj} f|^2$ dominates $|\Delta Q^{kT} f|^2$, while $Q$ preserves the Lipschitz bound. The natural allowance of arbitrary symmetric norms, rank-order spectra or other nonlinear statistics does not suffice.

**Theorem.** On the class of connected simple $d$-regular graphs with nonnegative half-lazy Ollivier curvature, (1) fails for every finite-valued permutation invariant $B:[-1,1]^d\to\mathbb R$ and every fixed $c>0,k\ge1$ if $d\ge6$. For $d=5$ the same holds assuming only continuity at the two signed gradient spectra displayed below. One can restrict to finite graphs, and to 1-Lipschitz $f$.

## 1. Two harmonic spectra with the same value

Use the 5-regular periodic strip from [the first doubling note](doubling.md): for integer $n$ form consecutive layers $L_n,B_n,R_n$ at heights $3n,3n+1,3n+2$. In each layer make a clique, of size 2 with labels $0,1$ for $L_n,R_n$, and size 4 with labels $ij\in\{0,1\}^2$ for $B_n$. In block $n$, join $B_{ij}$ to $L_i,R_j$. Join $R_n$ completely to $L_{n+1}$. To pass to any degree $d\ge5$, take the Cartesian product with $K_{d-4}$ (so $K_1$ adds no edges). Cartesian products of regular graphs preserve the assumption: write $Q$ as a convex combination of the coordinate half-lazy kernels with degree weights, using an optimal coupling in the changing coordinate and synchronous updates otherwise. Complete graphs comply directly.

For the strip, cancel mass $1/10$ at each endpoint of an edge, send $4/10$ between the endpoints, and pair the four other neighbors at total distance at most 6. Within $L,R$ the two common neighbors across the complete join are fixed and the other two can pair inside $B$. Within $B$ fix its two common clique neighbors and pair the two adjacent outer vertices within their own cliques. Across a complete join fix the two common clique mates and pair the other two arbitrarily at distance at most 3 each. On $L_0\to B_{00}$ (labels within a block), fix $B_{01}$, pair $L_1$ to $B_{10}$, and the two previous $R$ vertices to $B_{11},R_0$ at distances at most 2 and 3. The other edges follow by symmetry. The certificate also works after quotient by any sufficiently long period.

The height $h$ is harmonic, with signed gradient spectra
\[
          a=(1,-1,0,0,\ldots),\qquad b=(1,-1,1,-1,0,\ldots)
\]
on $B$ and $L,R$ respectively. Thus (1) gives $H_h\le Q^k H_h$. This periodic function is constant by the maximum principle on the period quotient (laziness gives full edge support). Consequently
\[
                           B(a)=B(b)=:\beta . \tag{2}
\]
Although $h$ itself does not descend to the quotient, the assertion is local in radius $k+1$: if (1) is known only on finite graphs, apply it on arbitrarily long cyclic quotients using the local values of $h$ on that ball. Distances between its points are unchanged for large periods, and the values extend 1-Lipschitzly to the finite quotient by the minimum of upper distance cones. This same localization applies to any finite number of lattice steps below.

## 2. Continuous statistics: an elementary degree-five contradiction

On $\mathbb Z^2\square K_2$ let $f(i,j,z)=i+\varepsilon j^2$, $\varepsilon=1/(2(R+2k+2))$ for an integer $R\to\infty$. Work only on $|j|\le R+2k+1$, where this is 1-Lipschitz, extending by constant clamping of $j$ past the ends of this strip. On $|j|<R$ we have $Q^k f=f+k\varepsilon/5$ also at neighbors, and $\Delta Q^k f=\varepsilon/5$. Denote the statistic at level $j$ by $U_j$. Then (1) says
\[
                     Q^k U_j-U_j\ge c\varepsilon^2/25.
\]
Start the projected $Q^k$ walk at $0$ and stop it on first reaching $|j|\ge R$, at time $\tau$. The increments have mean 0, variance $k/5$ and size at most $k$. Thus $\mathbb E\tau\ge 5R^2/k$ by the square martingale; stopping first at $\tau\wedge n$ also proves finiteness by the upper bound $(R+k)^2$. The inequality forces
\[
           \mathbb E U_{j_\tau}-U_0\ \ge\ c\varepsilon^2R^2/(5k).
\]
Yet the signed gradients at $j=0$ tend to $a$, and those on $R\le|j|\le R+k$ tend uniformly to permutations of $b$. By (2) and the assumed continuity the left side tends to zero, while the right side tends to $c/(20k)>0$.

## 3. Arbitrary finite-valued statistics: degree at least six

On $\mathbb Z^3\square K_{d-5}$ take
\[
      f(i,j,l,z)=i+\frac{|j+l|-|j-l|}{2},\qquad U=j+l,\quad V=j-l .
\]
The three lattice factors are nonnegatively curved by synchronous translation. This $f$ is 1-Lipschitz; off $U=0$ and $V=0$, exactly one of the two transverse coordinates has unit slopes and the other zero, giving spectrum $b$. Only finitely many signed gradient spectra occur anywhere for $f$. The transverse part of $f$ is odd in each of $j,l$, and this remains true under heat flow by reflection. Hence at the origin $Q^m f$ has spectrum exactly $a$ for every $m$.

Under $Q$ the pair $(U,V)$ increments by each of $(\pm1,\pm1)$ with probability $1/(2d)$ apiece and holds otherwise. Let $p_t$ be the one-coordinate walk's law from 0 after $t$ steps; its characteristic function per step is $\phi(x)=1-2/d+(2/d)\cos x$. Since $\Delta |U|=(2/d)\mathbf1_{\{U=0\}}$, we have
\[
           \Delta Q^t f=(p_t(U)-p_t(V))/d.
\]
Writing $T=kM$, (1) iterated $M$ times at the origin yields
\[
  \beta+\frac{c}{d^2}\sum_{m=1}^M
       \mathbb E[(p_{km}(U_{T-km})-p_{km}(V_{T-km}))^2]
             \le Q^T H_f(0). \tag{3}
\]
The right side tends to $\beta$ by (2) and $p_T(0)\to0$, the latter immediate from Fourier inversion and dominated convergence.

Here is an elementary uniform lower bound for the middle terms, avoiding any local limit theorem. Put $t=km$, $s=T-t$, $T/3\le s,t\le 2T/3$, $\lambda=T^{-1/2}$, and let $Y=p_t(U_s)-p_t(V_s)$ and $Z=\cos(\lambda U_s)-\cos(\lambda V_s)$. Fourier inversion and symmetry give
\[
 \frac{\mathbb E[YZ]}2=\int_{-\pi}^{\pi}\phi(x)^t
      \left(\frac{(a_x+b_x)^s+(a_x-b_x)^s}2-a_x^s\right)\frac{dx}{2\pi},
\quad
 a_x=1-2/d+(2/d)\cos x\cos\lambda,\quad
 b_x=(2/d)\sin x\sin\lambda .
\]
Indeed the two same-coordinate terms use $\phi(x\pm\lambda)=a_x\mp b_x$, and the mixed terms use the joint characteristic function $a_x$. All even binomial terms are nonnegative, as $a_x,\phi(x)\ge0$. For $x\in[\lambda,2\lambda]$ and large $T$, both $\phi(x)^t$ and $a_x^{s-2}$ have strictly positive lower bounds depending only on $d$ (each base is $1-O_d(T^{-1})$), and $b_x\ge1/(2dT)$. Retaining just $\binom{s}{2}a_x^{s-2}b_x^2$ gives $\mathbb E[YZ]\gtrsim_d T^{-1/2}$. Since $|Z|\le2$, each middle expectation in (3) is $\gtrsim_d T^{-1}$. There are $\asymp T/k$ such terms, contradicting (3).

The statistic here may depend arbitrarily on degree but not separately on the geometry, the vertex, the graph or a larger gradient neighborhood. No exclusion of such richer inequalities or of global semigroup methods follows.

## Relation to known estimates

This is not an obstruction to reverse Poincaré, which is known under nonnegative Ollivier curvature by a different coupling argument (see [the reverse Poincaré theorem](https://www.sciencedirect.com/science/article/pii/S0021782422001714)). It is not a counterexample to Bochner inequalities under stronger hypotheses such as Bakry–Émery curvature, and does not contradict [known bounded-degree polynomial volume growth](https://arxiv.org/abs/2612.08697). No claim is made that (1) itself is a published conjecture.
