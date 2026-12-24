# Time neighborhoods and the local time of exceptional percolation

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r410.md). This is not peer review or formal verification.

This concerns [Hammond–Pete–Schramm (HPS), *Local time on the exceptional set of dynamical percolation, and the Incipient Infinite Cluster*, Conjecture 2.1 and Question 2.7](https://arxiv.org/pdf/1208.3826#page=13). We use the mean-one normalization of local time per unit time. The content statement here is **expectation-normalized**. In particular it does not assume or prove a pure power with constant prefactor for the window-hit probability.

## 1. Results

Consider critical dynamical site percolation on the triangular lattice, in stationarity on the real line. Each bit is resampled independently at rate 1. Let
$$
   E=\{s:0\leftrightarrow\infty\text{ at }s\},\qquad
   q_t=\mathbb P(E\cap[0,t]\ne\varnothing).
$$
Let $\mu$ be the IIC-martingale local time of [HPS Theorem 1.6](https://arxiv.org/pdf/1208.3826#page=5). For $A_R$ the event of connection from zero to graph distance $R$, put $\pi_R=\mathbb P(A_R)$, and set
$$
 L_R(ds)=\frac{\mathbf1_{A_R}(\omega_s)}{\pi_R}\,ds,\qquad
 U_t(ds)=\frac{\mathbf1_{\{E\cap[s,s+t]\ne\varnothing\}}}{q_t}\,ds .
$$

**Theorem.** For each bounded interval $I$, for some $\eta>0$,
$$
  \|L_R(I)-\mu(I)\|_2\lesssim_I R^{-\eta},\qquad
  \|U_t(I)-\mu(I)\|_2\lesssim_I t^\eta\quad(0<t\le1).               \tag{1}
$$
Almost surely both limits hold on all bounded intervals, as $R\to\infty$ through the integers and $t\downarrow0$ through all real values. In particular
$$
   \frac{|\{s\in I:\operatorname{dist}(s,E)\le\epsilon\}|}
        {q_{2\epsilon}}\ \longrightarrow\ \mu(I)
                   \qquad\text{almost surely and in } L^2.         \tag{2}
$$
This gives Conjecture 2.1 and identifies the random measure in the first part of Question 2.7 up to a deterministic normalization. Here $q_t=t^{5/36+o(1)}$; replacing $q_{2\epsilon}$ by a fixed multiple of $\epsilon^{5/36}$ requires a sharper asymptotic. There is no claim about Hausdorff gauges.

**Square-bond extension.** The same conclusions (1), (2), without the stated numerical exponent for $q_t$, hold for critical square-lattice bond percolation, with edges resampled and the corresponding origin IIC. In $L_R$ one may use graph-distance or square boxes. We specify the inputs for this extension. In both models HPS's construction amounts to integrating the density of the IIC restricted to larger and larger finite sets of bits relative to the critical product measure. We work with *origin* percolation times, not the union over origins.

The main issue is controlling Fourier mass escaping to distant locations when the functional is a hit **somewhere in a time window**. In §4 we condition on inner and outer bits, use the necessary arm probabilities in those regions as weights in a randomized algorithm, and leave thin collars free of spectral bits. This last step costs no growing factor, because a small spectral set misses most choices of collars.

## 2. Inputs and window estimates

Use concentric vertex balls $B_l$ of graph distance on the triangular lattice and maximum norm on the square lattice. Identify sites or edge midpoints with their positions; for spatial cuts write $|x|$ for the hexagonal norm extending triangular graph distance or for the maximum norm, respectively. Finite bit sets $D_l$ consist of the bits with $|x|\le l$. Changes of one layer at a cut can always be covered by fixed margins. On square bonds, graph-distance balls in the definition of $L_R$ need only be sandwiched between $B_{\lfloor R/2\rfloor}$ and $B_R$. Other estimates below use the axis-aligned squares, not diamonds.

Use $\pi(u,v)$ for one arms between scales $u,v$ and $a(u,v)$ for alternating four arms, and write $\pi(v),a(v)$ for the versions from microscopic scale, with
$m(v)=v^2 a(v)$. Take costs 1 on empty scale ranges. These are comparison weights: $\pi(v)\asymp\pi_v$, not an identification of every inner or outer convention. We use RSW and quasi-multiplicativity. For some constants
$$
       0<\xi<A<1/2<B<1,\qquad \gamma=A/B<1,
$$
we have, for $1\le u\le v$,
$$
    (u/v)^A\lesssim\pi(u,v)\lesssim(u/v)^\xi,\qquad
    (u/v)^{2-B}\lesssim a(u,v),\qquad
    (v/u)^B\lesssim m(v)/m(u)\lesssim(v/u)^2.                       \tag{3}
$$
For triangular sites use the exponents $5/48$ and $5/4$. For square bonds use [Duminil-Copin–Manolescu–Tassion, (6.10), (6.22)](https://arxiv.org/pdf/2007.14707#page=26) at $q=1$: half-plane one arms have the lower bound with $A<1/2$ and the four-arm lower bound follows by half-plane quasi-multiplicativity. We use also the two-opposite-color arm probability $O(u/v)$ in a half-plane parallel to a side of the chosen ball, by [the same paper (6.8)](https://arxiv.org/pdf/2007.14707#page=26) and [Tassion–Vanneuville (TV), (14)](https://arxiv.org/pdf/2011.04572#page=17), using lattice symmetries. For RSW, arm estimates and changes of scale see also [Garban–Vanneuville §2.1](https://arxiv.org/pdf/1605.04766#page=7). No boundary exponent in a reentrant corner is required.

Let $P_s$ be the noise semigroup, retention $e^{-s}$. Write $r_s=\ell(1-e^{-s})$ for the sensitivity length of [TV (2), Theorem 1.4 and §10](https://arxiv.org/pdf/2011.04572#page=6); $m(r_s)\asymp1/(s\wedge1)$ by bounded neighboring ratios. Set $r_0=\infty$. Two one-arm tests on the same annulus at time separation $s\ge0$ have joint cost at most a constant times
$$
        J_s(u,v)=\pi(u,v)\pi\big(\min(v,\max(u,r_s)),v\big).          \tag{4}
$$
Use a single test up to $r_s$ and TV's double test beyond, with supports disjoint by fixed-factor trimmings. These weights are uniformly quasi-multiplicative and tolerate fixed factors in radii or in positive time separations. In particular
$$
   J_s(1,v)\lesssim\pi(v)^2/\pi(v\wedge r_s)
                  \lesssim\pi(v)^2(1+s^{-\gamma}),\qquad s>0.      \tag{5}
$$

### Window lemma

Let $F$ be a one-arm indicator either from zero to radius $v$ or from layer $u$ to layer $v$, $v\ge 4u$, using the balls just chosen. For the latter event take paths in the induced ring of layers $u,\ldots,v$ with endpoints on the two layers. In the former case use $u=1$ in weights. Write $V$ for the number of pivotal bits for $F$, and $C_0=F,C_1=V$. Then
$$
 \mathbb E[C_i(\omega_0) C_j(\omega_s)]
               \lesssim m(v)^{i+j} J_s(u,v),\qquad i,j\in\{0,1\}.     \tag{6}
$$
Consequently, if $t m(v)\le C$ and $H$ denotes occurrence of $F$ at least once in a window of length $t$, then
$$
        \mathbb P(H)\lesssim\pi(u,v),\qquad
        \mathbb P(H,H')\lesssim J_s(u,v)                            \tag{7}
$$
for two windows of length $t$ separated by a **gap** $s\ge0$. Constants may depend on $C$. Tests with $1\le v/u\le C'$ in (7) need only the trivial bound.

Here are details, including the local moments used to justify (6). Decompose potential pivotals by dyadic bands $k\le |x|<2k$, grouping bounded radii together. In a band there is a local majorant $Y_k$ for the pivotal count, using only bits in $[k/C_*,C_* k]$ radially (including the origin in the first few bands), for a fixed $C_*$. For each fixed positive integer $p$,
$$
                          \|Y_k\|_p\lesssim_p m(k).                 \tag{8}
$$
For points of the band near a boundary of the ring, divide into chunks of diameter $O(l)$ according to dyadic distance $l$ to the nearest corner, capped at $k$ and floored at 1. There are boundedly many chunks per $l$: for $l<k$ use boxes around the finitely many corners. A ball of radius $c l$ around the point, $c$ small, sees at most one straight side, provided the boundary component is of size comparable to or larger than $k$. A much smaller inner component is away from the band. The width condition separates the two components. In the origin problem only the outer boundary is used. Bounded radii cost constants.

For a bit $x$ in a chunk, take $\Delta_x$ to be its distance (floored at 1) to the relevant boundary or infinity if none. Test four arms up to $\Delta_x$ and, beyond $\Delta_x$, two opposite arms in the half-plane containing the ring locally, up to scale $cl$, with constant-factor buffers. These are necessary at a pivotal. Indeed there is a successful simple path through the bit and in the failed state a closed separator circuit surrounding the inner source through the bit (dual edge on bonds). For bonds take the external boundary of the flooded set starting with the entire inner box, or just the origin. On triangular sites start with the entire box one layer inside the initial layer and flood open sites. In failure the outer neighbors are closed, giving the usual surrounding circuit by triangular site duality: the outside contour of the union of reachable hexagons gives a walk of neighboring closed hexagons, from which one retains a simple circuit around the source. For an origin source use its open cluster; a closed pivotal origin is a bounded-scale exception. These circuits stay between the two layers up to a bounded margin and separate the source from the terminal layer (a site on the terminal boundary cannot be strictly inside a circuit contained in that convex polygon). They must use the bit since changing it succeeds. The successful path has an arm to at least one far end, and the circuit goes around the source and hence extends a distance of order $k$. Inside the distance to both boundaries the two branches of each give four alternating arms; on the side range only one of each color is needed. The half-plane may be enlarged by bounded distance for the lattice drawing.

We give the moment count to make clear the uniformity in the collar. Count sites or bits passing the local tests, using the existence of the indicated arms across the specified ranges. On any subrange $1\le b\le h\le l$ the implied tests cost at most
$$
           C\,a(b,h)\frac{w_h(x)}{w_b(x)},\qquad
           w_h(x)=\big(h/(h\wedge\Delta_x)\big)^{1-B}.               \tag{9}
$$
Indeed use (3) to compare the side cost $b/h$ to $a(b,h)$, splitting at $\Delta_x$. The subtests can be confined between constant multiples of $b,h$, trimming as needed. For distinct $x_1,\ldots,x_j$ in the chunk let $T$ be a minimum spanning tree, with edge lengths $d_e$ floored at 1. The joint probability is at most
$$
                 C_j a(l)\prod_{e\in T} a(d_e)
                                 \prod_i w_l(x_i).                 \tag{10}
$$
To verify it, recursively cut a longest tree edge of length $d$. The two groups have separation at least $d$ and diameter at most $(j-1)d$; their subtrees are minimal. Use the induction tests in disjoint balls up to scale $\min(d,l)/10$ about their points, and an additional test at a representative of the union from beyond a large multiple of $jd$ to the parent scale $l$ if available. Their supports are disjoint. At every recursion the current diameter is at most a fixed multiple of the current scale depending only on the original $j$, and bounded radii can be omitted. Quasi-multiplicativity combines the two child factors $a(d)$ with $a(d,l)$ into $O_j(a(d)a(l))$, allowing comparable changes. In (9) the representative's weight extends from child to parent by telescoping; increase all other weights to their parent values. This proves (10) starting from (9).

The sum of $w_l$ in a ball of radius $h\le l$ is $O(h^2(l/h)^{1-B})$ by the straight-strip count, also with finitely many possible sides. Consequently
$$
      \sum_{y\ \mathrm{in\ chunk}} a(1\vee |y-x|)w_l(y)
       \lesssim \sum_{h\le C l\ \mathrm{dyadic}}
                    m(h)(1+l/h)^{1-B}\lesssim m(l)
$$
since $B>1-B$. Sum (10) over labeled trees and strip leaves, finishing with $a(l)\sum_x w_l(x)\lesssim m(l)$. Coincident points just reduce $j$. This bounds the $p$-norm of a chunk count by $C_p m(l)$; summing over $l\le k$ proves (8).

For (6), given a marked pivotal in one copy, the successful state still necessitates radial arms on each radial gap **outside** the marked band's enlarged support. With up to two marked bands remove both support ranges, trimming by further fixed factors to ensure independence. On the remaining gaps one arms are necessary in both copies, regardless of the fillings at the marks. Their combined cost is $O(J_s(u,v))$ by (4) and quasi-multiplicativity, since only boundedly many bounded-ratio ranges were lost. The local counts in the removed bands have product expectation at most $C m(k)m(k')$ by Cauchy–Schwarz even for overlapping bands, or $C m(k)$ for one. Sum the dyadic bands using (3).

To deduce (7), dominate each hit by the indicator at its nearer endpoint to the other window plus the number of changes of $F$ in that window. A change has rate $V/2$. For an earlier marked change one uses the distribution **after** the change, and for a later change the distribution before it. Both intensities in stationarity are $(V/2)d\mathbb P$ by reversibility: each pivotal flip and its reverse have the same stationary flux. The Markov property between the marks therefore bounds the integrated terms by $C t^{i+j} m(v)^{i+j} J_s(u,v)$ via (6), since the time separation is at least $s$. Equivalently one can first do this calculation with the finite transition matrix of flip rates. The one-window bound uses the first moment, also given by the band argument or by (6) at $s=0$ and Cauchy–Schwarz on $\{F=1\}$ together with the flip symmetry. This proves (7).

## 3. Normalization and disjoint-window correlations

We now study a generic window functional $H$. In the hit problem let $r=r_t$ for small $t>0$, take $H$ to mean a hit of $E$ in $[0,t]$, and set $q=q_t$. We can instead take a hit of $A_R$ for any $R\ge 10r$, with $q=\mathbb P(H)$, keeping constants uniform. In the static occupation problem take $H=A_R$ at time zero, $t=0$, $q=\pi_R$, and $r=R$ (or a fixed fraction of $R$ for graph-distance square-bond balls). Thus $H$ always requires reaching at least radius $r$ at a time in the window. In all cases
$$
                             q\asymp\pi(r).                        \tag{11}
$$
For the nonstatic cases the upper bound is (7). For the lower bound use the occupation of $A_R$ in $[0,t]$. By (4) its second moment is at most
$$
         C t\pi_R^2\int_0^t\frac{ds}{\pi(r_s)}
                      \lesssim t^2\pi_R^2/\pi(r)
$$
because $\pi(r)/\pi(r_s)\lesssim(t/s)^\gamma$ for $s\le t$, by (3). For graph-distance square bonds one can use inscribed squares in the upper bound. The mean is $t\pi_R$, so use the second moment inequality and let $R\to\infty$. The nested hit probabilities converge to $q_t$: compactness of the time interval yields an accumulation time with all arms in the state or its left limit. Almost surely neither left nor right states at any update percolate from zero, by conditioning on each individual bit's clock and using absence of critical percolation, even after changing one bit. Thus the accumulation time is a hit. See also [HPS Lemmas 2.3, 2.6](https://arxiv.org/pdf/1208.3826#page=14). On the triangular lattice $m(r)=r^{3/4+o(1)}$ and $\pi(r)=r^{-5/48+o(1)}$, giving the asserted exponent of $q_t$.

Write $\phi(\omega)=\mathbb P(H\mid\omega_0=\omega)$, and use the real Walsh basis indexed by finite sets of bits. For two windows separated by a gap $s\ge0$, stationarity, reversibility and the Markov property give joint probability
$$
    \langle \phi,P_s\phi\rangle
       =\sum_S e^{-s|S|}\widehat\phi(S)^2
       \ \lesssim\ q^2 (1+s^{-\gamma})\qquad(s>0),                  \tag{12}
$$
by (7), (5) at radius $r$. Let $N(I)$ be the integral over starting times in $I$ of the hit indicator divided by $q$ (or of the static indicator for the occupation problem). Let $\mathcal F_M$ record the entire paths on $D_M$ and let $N^M(I)$ be the conditional expectation given $\mathcal F_M$. For disjoint windows the product expectation of the projected indicators has the same formula (12) with the sum restricted to $S\subset D_M$: the projected functional only uses the paths on $D_M$ during its own window, and its initial conditional function is $\mathbb E[\phi\mid\omega|_{D_M}]$. Consequently
$$
 \|N(I)-N^M(I)\|_2^2
  \ \lesssim_I\ \frac{t}{q}+
       \int_0^{|I|}\frac1{q^2}
             \sum_{S\not\subset D_M}e^{-s|S|}\widehat\phi(S)^2\,ds. \tag{13}
$$
Here the overlapping windows have product probability at most $q$, and the projected product is nonnegative. In particular there is no use of an estimate singular at zero for overlapping windows. By (3), $t/q\lesssim r^{A-B}$.

## 4. A weighted revealment estimate with two thin collars

We prove, uniformly for $2\le M\le r/100$ and bounded $T$, that
$$
     \int_0^T \sum_{S\not\subset D_M}
              e^{-s|S|}\widehat\phi(S)^2\,ds
                          \lesssim_T q^2 M^{-\nu}                  \tag{14}
$$
for some $\nu>0$. It suffices to prove it for finite $R$: the nested hit indicators converge in $L^2$ and hence their initial conditional functions do also.

We use the following version of [Schramm–Steif, Theorem 1.8](https://arxiv.org/pdf/math/0504586#page=6). An adaptive algorithm querying fair input bits, with independent auxiliary randomness, returns $Y$ whose conditional mean given the input is $f$. If every bit of a set $W$ has query probability at most $\delta$, then
$$
             \sum_{S\subset W,\ |S|=j}\widehat f(S)^2
                                  \le j\delta\,\mathbb E Y^2
                                  \qquad(j\ge1).                   \tag{15}
$$
Indeed let $g$ be that homogeneous projection. Given the transcript (including auxiliary randomness), unqueried bits are still independent fair bits. The degree $j$ part in those bits retains exactly the coefficients for sets disjoint from the queries. Thus the squared norm of the conditional mean of $g$ on the transcript is at most $j\delta\|g\|_2^2$, by subtracting this retained energy in expectation. Apply Cauchy–Schwarz to $\|g\|_2^2=\mathbb E[Yg]$.

Fix $s>0$, and apply the algorithm to
$$
                  f=P_{s/4}\phi.
$$
One can realize this function by using the input as a base configuration, running independent bit dynamics for $s/4$ and then observing the window. For a dyadic shell of positions $D\le |x|<2D$ with $D$ large and $D\le r/100$, choose two disjoint radial collars, one in $[D/4,D/2]$, the other in $[3D,4D]$, each of width $w=\lfloor\sqrt D\rfloor$. Condition on all **base** bits strictly inside the first collar and strictly outside the second. Call these regions inner and outer. The free middle includes both collars. Let $W$ be the middle with the two collars removed, so in particular it contains the shell.

Require two necessary trajectory tests: a one arm from zero to $D/8$ in the inner region sometime during the window, and one from $5D$ to $r$ in the outer region sometime during the window. The times need not agree. Tests use only their own regions, with rounding or a two-layer margin. Given the fixed base bits, simulate the trajectories in these two regions independently conditioned to pass their own tests. Let $p_i,p_o$ be the two test probabilities given their respective base bits. Return $Y=p_i p_o$ times the hit indicator in this simulation (return zero for a zero weight). For the middle use unconditioned evolution from its input bits. Conditional on every full base configuration this is an unbiased estimator of $f$, since $H$ implies both tests. By independence of the two pinned regions and (7),
$$
          \mathbb E[p_i^2 p_o^2]\lesssim
             J_{s/2}(1,D)J_{s/2}(D,r)
                        \lesssim q^2(1+s^{-\gamma}).               \tag{16}
$$
In fact two independent runs from the same stationary base, each with a delay $s/4$, give exactly the two-window probability with gap $s/2$, after reversing one run. The expectation in (16) is over the pinned base bits.

Here is the query rule on the free input. Explore from the origin, querying a middle bit's input and generating its entire trajectory only if needed. Start at zero, checking it first for site percolation. Repeatedly inspect unexamined neighbors or incident edges of vertices already reachable from zero at **some** time by a path of examined open bits at that same time, until the answer is determined. One may regard all bits in the two simulated regions as examined. Reachability can be checked exactly since only finitely many jumps occur in the finite system. The procedure decides the event: any missing successful path would have a first unexamined bit. For a query at $x\in W$, a neighbor must be reachable and there must therefore be an open path in the middle at some one time from bounded distance of $x$ to distance $c w$. This uses that the whole ball of radius $c w$ around $x$ is free, even if the path has previously come back from the pinned exterior. Completing all free trajectories in advance gives their stationary product law, independently of the pinned simulations, when averaging over the free input and auxiliary variables. By (7) and boundedly many possible starting vertices, the query probability given the pinned base is at most
$$
                              C\pi(w)\lesssim D^{-\xi/2}.          \tag{17}
$$
No uniform revealment bound is needed on the collars themselves.

Apply (15) conditionally and average using (16). Parseval in the pinned variables says that the conditional coefficient squares averaged over those variables sum exactly the full coefficient squares with the specified intersection with the free middle. Thus for $1\le j\le K=\lfloor D^{\xi/10}\rfloor$, the sum of $\widehat f(S)^2$ over sets with $j$ free bits all in $W$ is at most $C j D^{-\xi/2}q^2(1+s^{-\gamma})$. Choose each collar uniformly among a family of $\gtrsim\sqrt D$ disjoint collars in its indicated band. Every $S$ of size at most $K$ hitting the shell misses both collars for at least half of all choices when $D$ is large. It then contributes for some $1\le j\le K$. Summing over $j$, averaging, and using the remaining damping for $|S|>K$ via (12), gives
$$
    \sum_{S:\ S\ {\rm hits\ the\ shell}}
             e^{-s|S|}\widehat\phi(S)^2
       \ \lesssim\ q^2(1+s^{-\gamma})
                     \big(K^2 D^{-\xi/2}+e^{-sK/2}\big).           \tag{18}
$$
Here $\widehat f(S)^2=e^{-s|S|/2}\widehat\phi(S)^2$.

For the entire exterior $|x|\ge D$ at a scale $D\asymp r$ with $D\le r$, use just the inner collar and pin only its interior. The first test suffices for (16) because $\pi(D)\asymp q$, and the same query rule and bound (17) hold everywhere beyond that collar. Hence (18) holds for this whole exterior at once, without paying for an unbounded number of shells. Integrating (18), the second term contributes $O_T(K^{\gamma-1})$ after normalization, and the first also decays as a fixed power of $D$. Sum over shells starting at $M$, doubling until the first scale larger than $r/100$ and then using the exterior estimate. Bounded scales use (12). This proves (14).

## 5. Conditioning on the inner bits

We spell out the uniform IIC comparison used here. This is the usual open-circuit coupling of [Kesten](https://doi.org/10.1007/BF00776239); compare [Garban–Pete–Schramm, *Pivotal, cluster and interface measures*, Proposition 5.2](https://arxiv.org/pdf/1008.1378#page=69). A form with an arbitrary exterior continuation is convenient.

Suppose the configuration is frozen on $D_J$ during a window, and we condition on reaching a distant terminal beyond $B_{2J}$ from zero at some time, using arbitrary independent exterior trajectories. This can be any of the hits or the static tests above, of positive probability; a finite terminal surrounding $B_{2J}$ suffices by passage to the limit. On $D_M$, $M\ll J$, the resulting law of the inner configuration differs from the IIC by at most
$$
                            C(M/J)^c                              \tag{19}
$$
in total variation for some $c>0$. The needed properties are monotonicity in the frozen bits and factorization at an open circuit surrounding zero inside the frozen region. Indeed when such a circuit is given, a successful connection is equivalent to zero connecting inside to the circuit and a successful exterior continuation from it. All its sites or edges stay open, so the two connections concatenate at any successful exterior time.

For completeness, compare two such conditioned laws by working from the outside in. An outermost open circuit in a given annulus can be exposed from the exterior without testing its strict interior. Here circuits go around zero; use lattice polygons, and on bonds include the open edges of the circuit in the exposure. The usual outermost-circuit property follows by taking the exterior envelope of open circuits: an excursion outside a proposed circuit giving a larger surrounding circuit can be detected using just it and its exterior. A chord lying strictly inside need not be tested. Thus after such an exposure, the inner law under our conditioning is product percolation conditioned on zero reaching that circuit.

We give a uniform minorization for the next circuit under this inner law. Let the given circuit $\Gamma$ surround $B_{16l}$ and be contained in $B_d$ where $d/l$ is bounded by a fixed constant. Take $d$ to be the same deterministic outer bound, increased by one layer, for all circuits in the given search annulus. For a possible outermost open circuit $\sigma$ in $[l,2l]$ put
$$
       \lambda_l(\sigma)=
       \frac{\mathbb P(\sigma\text{ is outermost in }[l,2l],\
                                  0\leftrightarrow d)}{\pi(d)} .
$$
The mass is at least a positive constant by RSW and Harris. The conditional probability for this $\sigma$ given connection to $\Gamma$ with $\Gamma$ open is at least $c_0\lambda_l(\sigma)$, uniformly. In fact the denominator for hitting $\Gamma$ is at most $C\pi(d)$ by the inner radius bound. The numerator is at least $\pi(d)\lambda_l(\sigma)$: in an unrestricted configuration, a path from zero to layer $d$ must touch $\Gamma$, and making $\Gamma$ open cannot spoil the connection to it and does not affect the trial annulus. Equivalently, the inside segment up to first touch suffices. This proves the minorization by quasi-multiplicativity.

Place $m\asymp\log(J/M)$ disjoint blocks of scales between $2M$ and $J/2$, using a sufficiently large **fixed** scale factor. In each block choose an outer search annulus of large fixed aspect ratio, with inner radius at least $16l$, and the trial annulus $[l,2l]$ farther in. Blocks are separated by fixed margins. In the two conditional laws expose from outside to the outermost circuit in each search annulus, if present, then couple the trial circuits using their common submeasure just proved whenever both searches succeed. This gives a fixed positive probability of agreement, after which one may use the same interiors. If a search fails, or after an unsuccessful trial, expose only through that block, with the correct conditional marginal laws, and continue. More explicitly, sample the search records from the conditional laws given previous outer records, couple the two trial-circuit variables by minorization, then fill the already passed layers from their conditional laws. On agreement the interior laws coincide by the open circuit property. No information inside a new search circuit was needed earlier. In each marginal, the probability that more than a quarter of the searches fail is exponentially small in $m$: at product measure this follows from independence and RSW by taking the search aspect ratio large; the event is decreasing and the original weighting of frozen bits is increasing, so use Harris. Thus except for this error, no agreement requires at least $m/2$ unsuccessful paired trials, of probability at most $(1-c_1)^{\lfloor m/2\rfloor}$ by successive conditioning. Comparing with static conditioning on a connection to radius tending to infinity proves (19).

Write $Z_M$ for the IIC density on $D_M$ relative to critical product measure and $\mu_M(ds)=Z_M(\omega_s)\,ds$. By independence of an outer annulus test and quasi-multiplicativity, $Z_M\lesssim1/\pi(M)\lesssim M^A$. The same bound holds for $\mathbb P(H\mid\mathcal F_M)/q$ when $M\le r/100$, since reaching from $2M$ to $r$ sometime in the window is necessary, and uses independent exterior bits; apply (7). It holds as well if the inner bits are frozen.

For $M\ll J\ll r$, compare $\mathbb P(H\mid\mathcal F_M)/q$ at a fixed starting time, say zero, to the conditional function obtained by freezing $D_J$ at its initial values and then conditioning on $D_M$ alone. In $L^1$ the cost with denominator $q$ is at most $C t J^2/q$, since the two events agree if no bit in $D_J$ updates, and the conditional expectation of the frozen indicator given $\mathcal F_M$ uses only its initial $D_M$ configuration. Changing its denominator to its own probability costs at most the same again. By (19) that normalized frozen conditional function differs from $Z_M$ in $L^1$ by $O((M/J)^c)$. Hence, using the original and limiting $L^\infty$ bounds,
$$
     \|N^M(I)-\mu_M(I)\|_2^2
          \ \lesssim_I\ M^A\left(t J^2/q+(M/J)^c\right).           \tag{20}
$$
We take $J=\lfloor r^{(B-A)/4}\rfloor$ and $M=\lfloor r^\delta\rfloor$ for a sufficiently small fixed $\delta>0$. The frozen hit has positive probability since $tJ^2/q\lesssim r^{-(B-A)/2}$. All terms in (13), (14), (20) after normalization are now polynomially small in $r$.

## 6. The martingale limit and almost-sure convergence

For clarity the approximation of $\mu$ by $\mu_M$ itself has a power rate. Apply (13), (14) to the static occupation $L_R$, and project the residual onto $\mathcal F_K$ for fixed $K\ge M$. As $R\to\infty$, the two projections of $L_R(I)$ on $\mathcal F_K,\mathcal F_M$ converge in $L^2$ to $\mu_K(I),\mu_M(I)$ by finite-cylinder convergence to IIC. Therefore
$$
               \|\mu_K(I)-\mu_M(I)\|_2^2\lesssim_I M^{-\nu}.
$$
Let $K\to\infty$. This yields the IIC-martingale limit with the same bound, identifying it with HPS local time; the exhausting sets of bits do not matter, by the consistency of these projections. In particular the argument applies also on square bonds. On either lattice the limit has no atoms: projecting (12) for the static occupation gives $\mathbb E[\mu(I)^2]\lesssim |I|^{2-\gamma}$ on intervals of length at most 1, hence the assertion by dyadic subdivision (or HPS Lemma 2.4). One may construct the random measure by the martingale limit on rational intervals, using this same estimate for continuity of its cumulative function. Combining with (20), (13) and (14) gives (1), since $r_t$ grows at least as a fixed power of $1/t$.

For the static result, on each dyadic range $2^j\le R\le2^{j+1}$ separate the integers into bins in which the normalizers $\pi_R$ differ by a factor at most $1+1/j$. There are $O(j)$ such bins by RSW. Apply (1) and Borel–Cantelli at the first and last integer in each nonempty bin; interpolate using the nested events. For the window result take $t_i=i^{-p}$ with $p$ sufficiently large and again use (1). The function $q_t$ is concave: for fixed $h>0$ the increment $q_{t+h}-q_t$ is the probability of a hit in $[0,h]$ and no hit in $[h,h+t]$, by stationarity. Thus $q_{t_i}/q_{t_{i+1}}\le t_i/t_{i+1}\to1$, and nesting interpolates all $t$. Do this on countably many rational intervals and then use the absence of atoms. A two-sided neighborhood is obtained by shifting the interval of starting times by $-\epsilon$ and using $t=2\epsilon$; the deterministic error at interval endpoints is at most $2\epsilon/q_{2\epsilon}\to0$ by (3), (11). As $E$ is almost surely closed, this proves (2).

## Reviewed companion from the December campaign

Full cold proof PASS for precise incremental scope. Incumbent R410 already gives one-arm L2 with power rates/a.s. and time-window/Minkowski; campaign simpler positive-time Fourier spatial pivotal localization also covers nonmonotone opposite-color two-arm event. Audit normalized annular factors retaining p_R², bulk four-arm two-time decay, boundary three-arm independent half-turn gives six-arm superquadratic exponent (Tassion–Vanneuville and Shmalo credited). Dyadic boundary shells sum R^{-c}; integrated noise Fourier projection and near-zero energy bound yield L2 Cauchy, finite cylinder static IIC identifies limit. Cumulative L2 uniform via atomlessness; two-arm local-time measure intensity one, stationary Palm IIC via finite cylinder test and support on infinite two arms. Distinct from existing one-arm stronger estimates; no full two-arm support equality/Minkowski claimed. See [hammond-pete-schramm-normalized-occupation-local-time](supporting/hammond-pete-schramm-normalized-occupation-local-time.md).
