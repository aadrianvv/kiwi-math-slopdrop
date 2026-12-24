# Sharp spatial upper bounds for small spectral samples

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r416.md). This is not peer review or formal verification.

We prove the two clustering inequalities in [Garban–Vanneuville (GV), *Exceptional times for percolation under exclusion dynamics*, §6, Conjectures 6.1–6.2, printed pp. 48–49](https://www.numdam.org/item/10.24033/asens.2383.pdf#page=50) ([preprint pp. 42–43](https://arxiv.org/pdf/1605.04766#page=42)). These are statements about the **static spectral law**, not a solution of the nearest-neighbor exclusion problem.

## 1. The statements

Take critical site percolation on the triangular lattice or critical bond percolation on the square lattice. Follow [GV §§2.1 and 2.3](https://arxiv.org/pdf/1605.04766#page=7) for square annuli, the coloring of the plane, and the spectral sample. Bits are represented spatially by sites or edge midpoints; a tile can meet a square even if its bit is just outside. Write $f_R$ for the $0,1$ indicator of a white path from $0$ to $\partial[-R,R]^2$ and $g_n$ for the $0,1$ indicator of a white left-right crossing of $[-n,n]^2$. For the independent fair signs use
$$
       \widehat{\mathbb P}_f(S=A)=\widehat f(A)^2/\mathbb E f^2,
       \qquad \widehat f(A)=\mathbb E[f(\omega)\prod_{x\in A}\omega_x].
$$
Thus the normalizing factors are $\alpha_1(R)$ and $\asymp1$, respectively, the latter by RSW. As in GV, $\alpha_j(u,v)$ is the $j$-arm probability, alternating for four arms, set to 1 for $u\ge v$; $\alpha_4(v)=\alpha_4(1,v)$ and $\alpha_1(v)=\mathbb P(f_v=1)\asymp\alpha_1(1,v)$. Put
$$
           m(u)=u^2\alpha_4(u),\qquad
           F(u,v)=(v/u)^2\alpha_4(u,v)^2.
$$

**Theorem.** Uniformly for $1\le r\le r_0$ and $R,n\ge1$,
$$
 \widehat{\mathbb P}_{f_R}\big(|S|<m(r),\
                  S\not\subset(-r_0,r_0)^2\big)
     \ \lesssim\ \frac{\alpha_1(R)}{\alpha_1(r)}F(r,r_0),          \tag{1}
$$
$$
 \widehat{\mathbb P}_{g_n}\big(|S|<m(r),\
                  \operatorname{diam} S\ge r_0\big)
     \ \lesssim\ F(r,n)F(r,r_0).                                   \tag{2}
$$
We take empty-set diameter zero. Either Euclidean or maximum-norm diameter works. The proof also allows $|S|\le C_0m(r)$ with constants depending on fixed $C_0$.

GV Theorem 2.8 and Corollary 2.9 give earlier polynomial radial clustering estimates. See also [Garban–Pete–Schramm (GPS), *The Fourier spectrum of critical percolation*, Remark 4.5 and §§7–8](https://arxiv.org/pdf/0803.3750#page=39). The key input below is [Tassion–Vanneuville (TV), *Noise sensitivity of percolation via differential inequalities*, Theorem 1.4, (2) and §10](https://arxiv.org/pdf/2011.04572#page=6), giving two-copy arm bounds. A size tail alone does not impose the second factor in (2). We use **local** noise interpolation, once for each of two separated boxes. Randomly translating the boxes lets the interpolation gain survive even for derivative sites very close to box edges. We do not require a sign rule for second derivatives.

## 2. Arm bounds

All geometric distances below can be taken in the maximum norm. Use RSW, quasi-multiplicativity of $\alpha_1,\alpha_4$ and the following bounds, for $1\le u\le v$ and some $0<\tau,\rho<1/10$:
$$
        (u/v)^{3/2-\rho}\lesssim\alpha_4(u,v)
                                      \lesssim (u/v)^{1+\tau}.     \tag{3}
$$
For the upper bound see e.g. [GV (2.5), (2.7)](https://arxiv.org/pdf/1605.04766#page=8) and (2.1) there. The lower bound on the triangular lattice follows from the four-arm exponent there. On the square lattice combine [Duminil-Copin–Manolescu–Tassion, Propositions 6.8 and 6.12, (6.10), (6.22)](https://arxiv.org/pdf/2007.14707#page=26) at $q=1$, using half-plane one-arm quasi-multiplicativity (free and full-plane edge laws agree on the half-plane at $q=1$). In particular
$$
     (v/u)^{1/2+\rho}\lesssim m(v)/m(u)\lesssim (v/u)^{1-\tau},
     \qquad F(u,v)\lesssim (u/v)^{2\tau}.                           \tag{4}
$$
$F$ is quasi-multiplicative in ordered radii. We also use the static alternating three-arm bound in any coordinate half-plane, $O((u/v)^2)$, and the two-arm, opposite-color bound $O(u/v)$ in a horizontal half-plane. See [GV (2.6) and the preceding orientation convention](https://arxiv.org/pdf/1605.04766#page=7), [TV (14)](https://arxiv.org/pdf/2011.04572#page=17), and [(6.7)–(6.8) here](https://arxiv.org/pdf/2007.14707#page=26). Either color order is allowed, by color exchange or primal-dual symmetry. Half-plane tests along translated lines are bounded by moving the line out to the next parallel one based at a lattice point within bounded distance and trimming the radii.

In a two-copy experiment each bit of $\omega$ is independently resampled with probability $h_x$ to make $\omega'$. Let $\ell(h)$ be TV's sensitivity length for homogeneous noise $h\in(0,1]$. By its definition and bounded ratios,
$m(\ell(h))\asymp h^{-1}$, allowing bounded changes of microscopic conventions. For $j=1,4$ write
$$
 J_h^j(u,v)=\alpha_j(u,v)\,\alpha_j\big(\min(v,\max(u,\ell(h))),v\big),
 \qquad J_h=J_h^4 .
$$
These weights are quasi-multiplicative uniformly in $h$. In particular $J_h(u,v)\ge \alpha_4(u,v)^2$. If $h_x\ge h$ on the support of an annular test for $j$ arms, its occurrence in **both** configurations has probability
$$
                              \lesssim J_h^j(u,v).                  \tag{5}
$$
Indeed for the same indicator $I$ in the two copies,
$\mathbb E[I(\omega)I(\omega')]=\sum_A\widehat I(A)^2\prod_{x\in A}(1-h_x)$,
so we can decrease the noise to $h$. Use the single-copy probability inside $\ell(h)$ and the double-copy upper bound of TV Theorem 1.4 outside it, separating the supports by fixed factors if the length lies between the radii. This also treats the cases $\ell(h)\le u$ and $\ell(h)\ge v$. All applications use deterministic annular tests, not tests selected by observing the configurations.

Fixed-factor trimmings in such tests, bounded changes of center or lattice drawing, and discarding bounded-ratio intervals change the estimates by at most constants. In particular, paths in the coloring of [GPS §2.1](https://arxiv.org/pdf/0803.3750#page=17) give the ordinary lattice arms on a slightly shorter annulus. For bonds, follow the primal or dual vertices of the tiles along each path (diagonal same-color random squares have the intervening vertex of that color); alternating order is preserved between the two rims. For three half-plane arms the middle path separates the other two; for full four arms each color is separated by the two paths of the other. One can take the mixed-color paths in the corresponding color interiors, since the separators used below avoid the closed opposite color. Conversely ordinary arms give colored paths up to bounded endpoint changes. RSW and quasi-multiplicativity allow a fixed admissible microscopic cutoff in comparisons. Each annular test can be taken supported within a bounded enlargement of the annulus, with disjoint supports for successive tests by the indicated trimmings.

## 3. Pivotal tests up to the boundary

Let $N=R$ or $n$ for the radial or crossing square. For a bit $x$ meeting the square let $d_i=1\vee(N-|x_i|)$, and put
$$
      \Delta(x)=\min(d_1,d_2),\qquad \kappa(x)=\max(d_1,d_2).
$$
These measure proximity to a side and to a corner. For $H\ge1$ define
$$
       W_H(x)=\left(\frac{H}{H\wedge\Delta(x)}\right)^{1-2\rho}
                          \frac{H}{H\wedge\kappa(x)} .
$$
For every box $Q$ of side at most $C_1 H$,
$$
                  \sum_{x\in Q} W_H(x)\lesssim_{C_1} H^2,          \tag{6}
$$
summing over relevant bits only. In the region $\kappa\ge H$, use the $O(Hl)$ side-strip count for $\Delta\le l\le H$. For $\Delta\asymp l\le \kappa\asymp k\le H$, the count is $O(lk)$ at the corners. Summing first over dyadic $l\le k$ leaves $O(H^{2-2\rho} k^{2\rho})$ per $k$, summable to the claim. Unit scales include the outside tile collar.

Suppose $x$ is pivotal in both copies. At scales $1\le u\le v\le N$ for the crossing event, or $v\le\|x\|_\infty$ in the radial case, there are necessary tests with joint cost at most
$$
                      C J_h(u,v)\frac{W_v(x)}{W_u(x)}               \tag{7}
$$
when the noise on their support is at least $h$. Here and below this is an upper bound for the probability of the tests, not conditional on pivotality. They can be confined between radii $C_*u$ and $c_*v$ about $x$, with $C_*$ large and $c_*$ small fixed arbitrarily, adjusting the estimate's constant. A short range may thus cost a constant and use no bits. The same necessity holds if pivotality in each copy is for some filling of bits **off the test support**, possibly different in the two copies.

Here is the geometry and cost. Cut $[u,v]$ at $\Delta,\kappa$, ignoring endpoints outside the interval. Trim constant factors at each cut.

* Below $\Delta$ use four alternating arms in both copies, giving (5).
* Between $\Delta$ and $\kappa$ use three alternating arms in a half-plane in **one** copy. On a range $[s,t]$ this costs $O((s/t)^2)$, hence $O(J_h(s,t)(t/s)^{1-2\rho})$ by (3).
* Beyond $\kappa$ use two opposite-color arms in a horizontal half-plane in one copy. The cost $O(s/t)$ is $O(J_h(s,t)(t/s)^{2-2\rho})$.

These independent costs multiply to (7). Transitions between distinct noise levels at any bounded number of further deterministic cuts are handled by applying (7) on the successive ranges; the $W$ factors telescope.

For detail on the necessary paths, in the crossing case draw a white crossing in the white state of $x$, and a black top-bottom crossing avoiding the closed white set in its black state. They have odd intersection parity and all intersections lie in the bit tile. These assertions can be used with polygonal paths and transverse intersections. Indeed, for a failing configuration the strict black path exists by disk crossing duality for closed white polygon unions: approximate the latter from outside by grid squares, using compactness to exclude connected white crossings of arbitrarily fine approximants, and take the complementary grid crossing. The strict path has a positive margin from white. At fixed mesh one can replace the square by a general-position rectangle moving the vertical target sides in slightly and the horizontal sides out slightly. Every white success persists by restriction, and each strict black path can be moved in from the vertical sides and extended a little, for the finitely many failing configurations simultaneously. The changes can be smaller than one lattice unit. Boundaries can be taken transverse to tile edges, avoiding tiling vertices, with corners in tile interiors. In this position the paths can be simple crosscuts, otherwise interior: incident white sectors are consecutive at each tiling vertex, so closed white paths can be pushed locally into white interiors. The black crosscut can be taken in the open complement of white. The marked sides give the parity.

In the radial case with $x$ far from zero, draw the successful white path to the boundary and, in the failed state, a simple closed polygonal separator around zero in the open complement of white, strictly inside the square. Indeed, the white component of zero in the square is then compact, disjoint from the boundary and at positive distance from the other components (finite polygon unions). Enclose it by the outer contour of a sufficiently fine grid neighborhood, resolving vertex contacts just outside that component. Again the intersections are odd and confined to the bit tile. The separator reaches at least distance $\|x\|_\infty$ from $x$, since it surrounds zero. For bounded $\|x\|_\infty$ only bounded-ratio tests are at issue.

To see alternation below $\Delta$, clip both curves at a generic outer rim in the trimmed range. All four crossing endpoints, or the radial path endpoints, are outside that rim, and any separator loop goes outside it too. Some pair of clipped components has odd intersection parity. Their four endpoints alternate, and their subpaths from the rim to the inner neighborhood of $x$ give the required arms. In the side range center a half-box on the nearest side at the projection of $x$, with an outer rim still well short of every other side. All intersections lie near its center. In the crossing case use as the first curve the one whose targets are not the nearest side or its opposite; in the radial case use the separator. Each component of this first curve meeting the bit tile has both ends on the outer rim, not on the straight side. A component meeting a component of the second curve oddly cuts off the arc between its two rim ends not containing the straight side. The latter component has an endpoint on that arc, since its endpoints lie on the boundary of the half-box and are on opposite sides of the cut. This gives the middle arm between the two arms of the first curve, in linear order. Allowing a radial white endpoint on the straight side does not affect the argument. Beyond $\kappa$, both curves have a portion from the bit tile to distance of order $N$ (or $\|x\|_\infty$ radially), and the horizontal side of the square supplies a half-plane wall. The changes of center in these half-plane tests are at most a constant times their inner scale. The clipping can use generic nearby radii; the arms then cross deterministic, slightly shorter annuli. This proof does not require that either curve visits the pivotal tile just once.

## 4. Interpolation and the gain at one box

Fix
$$
       \theta=\min(1/2,1/(2m(r))),\qquad z=1-\theta,\qquad
       h(a)=\theta+za\quad(0\le a\le1).
$$
Thus $\theta\asymp1/m(r)$, $\ell(\theta)\asymp r$ by (4), and $z^{|S|}$ is bounded below by a positive constant at the stated cutoffs. Use the unnormalized damped measure
$$
                   M_f(A)=z^{|A|}\widehat f(A)^2
$$
on subsets. For a box $B$, lower the retention from $z$ to $z(1-a)$ on its bits only. For two disjoint boxes $B,C$, lower the retention in $C$ also, to $z(1-b)$. For $D_x f=(f|_{x=1}-f|_{x=-1})/2$ one has
$$
 M_f(S\cap B\ne\varnothing)
    =z\int_0^1\sum_{x\in B}\mathbb E_a[D_x f(\omega)D_x f(\omega')]\,da,   \tag{8}
$$
$$
 M_f(S\cap B\ne\varnothing,\ S\cap C\ne\varnothing)
    =z^2\int_0^1\!\!\int_0^1\sum_{\substack{x\in B\\y\in C}}
       \mathbb E_{a,b}[D_xD_y f(\omega)D_xD_y f(\omega')]\,da\,db.          \tag{9}
$$
Indeed differentiate the two-copy formula of §2 in one or both parameters, then integrate. A differentiated bit drops out of the Walsh character and the remaining ones retain exactly the indicated factors. For an indicator, nonzero $D_xD_y f$ implies that $x$ is pivotal for some state of $y$ and $y$ for some state of $x$, not necessarily simultaneously. Bound the integrand termwise by the probability of nonzero derivatives in both copies.

Take a grid of half-open boxes of side $D/100$, with $D\ge1$, $D\gtrsim r$. For a bit $x$ write $d=d(x)$ for its distance to the grid lines, truncated below at 1. For the local tests at $x$ to a small fixed fraction of $D$, suppose that §3 applies, ignoring any other differentiated bit at distance comparable to $D$. Within a small fixed fraction of $d$ the noise is at least $h(a)$; in the rest it is at least $\theta$. For $d$ bounded we simply omit the inner tests. Applying (7) at the two ranges, the local cost is at most
$$
              C W_D(x)\, J_\theta(1,D)\,
                        \frac{J_{h(a)}(1,d)}{J_\theta(1,d)}.      \tag{10}
$$
As always, the estimate is unchanged up to constants when the available outer radius is only a fixed fraction of $D$.

The parameter integral satisfies
$$
       \int_0^1 \frac{J_{h(a)}(1,d)}{J_\theta(1,d)}\,da
                       \ \lesssim\ \frac1{m(r\wedge d)}.           \tag{11}
$$
To check it, put $v=r\wedge d$. The ratio is comparable to
$\alpha_4(\ell(h(a))\wedge v,v)$ by quasi-multiplicativity, $\ell(\theta)\asymp r$, and monotonicity of the first-passage length in the noise. Where $\ell(h(a))\ge v$, the parameter length is $O(1/m(v))$, since $m(\ell(h(a)))\asymp1/h(a)$ and $z\ge1/2$. Group the remaining lengths into dyadic ranges of size $l\le v$. Their contributions are bounded by
$$
       C\,\frac{\alpha_4(l,v)}{m(l)}
                      \asymp \frac{F(l,v)}{m(v)}.
$$
The sum converges uniformly by (4).

Finally translate the grid uniformly over a period, independently of the bits. For every fixed $x$,
$$
        \mathbb E_{\rm grid}\frac1{m(r\wedge d(x))}
                                     \lesssim \frac1{m(r)}.        \tag{12}
$$
Indeed $\mathbb P(d\le u)\lesssim u/D$ for $u\ge1$, and for $d\asymp l\le r$ the loss relative to $1/m(r)$ is at most $C(r/l)^{1-\tau}$. The dyadic sum is bounded for $D\gtrsim r$. This averages the **artificial** boundary cost; the true domain boundary is handled separately by (6).

## 5. Radial clustering

It suffices to consider $r\le R$. Otherwise the event is impossible unless $r_0\le R+O(1)$, in which case all three radii are comparable and the right side of (1) is bounded below. Cover the possible exterior bits by shells
$$
            D\le\|x\|_\infty<2D,\qquad D=2^j r_0,\quad j\ge0,
$$
stopping at $D\le R+O(1)$. For a given shell sum (8) over the grid boxes meeting it. The summation bounds its hit mass for every grid shift. All derivative bits have distance comparable to $D$ from zero; (10) applies about each of them.

There must also be one arms about **zero**, in both copies, from microscopic scale to a small fraction of $D$, and from a large multiple of $D$ to $R$ if this range is available. They follow from success in the appropriate filling and do not use the differentiated bit. These tests have supports disjoint from one another and from (10). By (5), their combined cost is at most
$$
                  C J_\theta^1(1,R)
                     \lesssim \alpha_1(R)^2/\alpha_1(r).
$$
This holds also if the outer test is absent, since then $R\asymp D$. Integrate (10) by (11), then average the shifts by (12); for the upper bound one may include all derivative bits at comparable distances. Each bit lies in just one box for each shift. By (6) the resulting damped mass is at most
$$
 C\,\frac{\alpha_1(R)^2}{\alpha_1(r)}
        \frac{D^2 J_\theta(1,D)}{m(r)}
       \ \asymp\ \frac{\alpha_1(R)^2}{\alpha_1(r)}F(r,D),          \tag{13}
$$
up to a constant, since $J_\theta(1,D)\asymp\alpha_4(D)\alpha_4(r,D)$. By quasi-multiplicativity and (4), $\sum_D F(r,D)\lesssim F(r,r_0)$. Remove the damping on the cutoff and divide by $\alpha_1(R)$ to get (1).

## 6. Chordal clustering

We may suppose $r\le n$, since otherwise the event is impossible or $n,r,r_0$ are comparable. For the event in (2) some two bits have maximum-norm separation at least $r_0/\sqrt2$ and at least 1 up to a fixed lattice constant. Use dyadic bands $D\le\|x-y\|_\infty<2D$ starting at $r_0/\sqrt2$ up to $O(n)$. If the starting scale is below 1, use the same construction at that scale, taking arguments below 1 in $m,J,W$ to be 1; the entire local estimate at bounded scales then just costs a constant.

For each $D$ take **two independently translated grids**, both of side $D/100$. Sum (9) over ordered box pairs $(B,C)$, first box from the first grid and second from the second, admitting a pair of points in the band. Every such pair consists of disjoint boxes, and all derivative bits $x\in B,y\in C$ have separation between $0.9D$ and $2.1D$. A spectral set witnessing the band hits one of these pairs. For fixed $x,y$ the grids select at most one such ordered pair.

Use disjoint local tests (10) at $x,y$, with parameters $a,b$ and their respective grid distances. Additionally use (7) about $x$ from a large multiple of $D$ to a small fraction of $n$, off both local supports and avoiding $y$. It is enough that $x$ be pivotal in some filling of $y$ in each copy. The extra cost for $D\le n$ is bounded by
$$
           C J_\theta(D,n)\frac{W_n(x)}{W_D(x)}
               \ \lesssim\ \alpha_4(D,n)^2\frac{W_n(x)}{W_D(x)}
$$
because $D\gtrsim r$. For $n<D\lesssim n$ take the cost as 1, comparable to the right-hand expression. The weight after combining the three ranges is therefore $W_n(x)W_D(y)$.

After applying (11) twice, drop the grid-dependent box-pair restriction **keeping** the deterministic separation restriction. Now (12) applies independently for the two grid distances. The full sum of weights is at most
$$
        \sum_x W_n(x)\sum_{y:\ \|y-x\|_\infty\le 3D}W_D(y)
                                                       \lesssim n^2 D^2
$$
by (6) twice. Thus the damped mass for the band is at most
$$
             C\,\frac{n^2 D^2}{m(r)^2}
                       J_\theta(1,D)^2\alpha_4(D,n)^2
                       \ \lesssim\ F(r,n)F(r,D).                   \tag{14}
$$
For $r\le D\le n$ this is just the identity up to constants obtained by replacing $J_\theta(1,D)$ by $\alpha_4(r)\alpha_4(r,D)^2$; the remaining bands have $D$ within constant factors of $r$ or $n$. Sum using (4) as in §5 and remove the damping at the cutoff. The crossing normalizer is bounded below. This proves (2).
