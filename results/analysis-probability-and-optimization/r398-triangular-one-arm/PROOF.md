# Sharp bulk one-arm probabilities by a stopped radial transform

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r398.md). This is not peer review or formal verification.

Research draft. We use critical site percolation on the triangular lattice with nearest neighbors at distance one, equivalently independent white and black hexagons with equal probabilities. The quantitative Cardy estimate used below, with **no domain diameter dependence**, is proved in [CARDY.md](CARDY.md).

## 1. Result and scope

Let $U$ be any finite simply connected hexagonal domain as in CARDY, with the origin a site of $U$. Let $R=\operatorname{crad}_0 U$, and let $\pi_U$ be the probability that a white path, including its endpoints, joins zero to a tile of $U$ sharing an edge with the exterior. Then for absolute constants $c_*>0$ and $\eta>0$,
$$
             \pi_U=c_* R^{-5/48}(1+O(R^{-\eta})).                  \tag{1}
$$
All errors are uniform, even for arbitrarily long fjords. We give no explicit evaluation of the lattice-dependent $c_*$.

In particular this gives a sharp asymptotic with power error for Euclidean and lattice graph radius (with their corresponding conformal scale factors). It gives two-sided constant bounds times $r^{-5/48}$ for **diameter** exceeding $r$, since the diameter is between the radius and twice the radius of the cluster of the origin. This addresses the one-arm part of [Schramm, ICM 2006, Problem 3.1, p.531](https://www.mathunion.org/fileadmin/ICM/Proceedings/ICM2006.1/ICM2006.1.ocr.pdf#page=541); (1) is not by itself an exact prefactor for diameter. See [Lawler–Schramm–Werner (LSW), *One-arm exponent for critical 2D percolation*](https://arxiv.org/pdf/math/0108211) for the exponent, and [Du–Gao–Li–Zhuang, Remark 1.6(1)](https://arxiv.org/pdf/2205.15901#page=6) for the exception of planar one-arm in their sharp arm results. No claim of novelty is made for planar polychromatic arms, including four arms.

[Camia, Theorem 2.1](https://arxiv.org/pdf/2312.11047#page=3) already gives the fixed-domain conformal-radius profile after normalization by the lattice one-arm probability. The absolute microscopic prefactor and power-error uniformity here are the proposed additions.

The continuum angular operator and conformal-radius transform are known; compare LSW §§2–3 and [Schramm–Sheffield–Wilson, *Conformal radii for conformal loop ensembles*](https://arxiv.org/pdf/math/0611687#page=2) at $\kappa=6$. Our point is to estimate a discrete transform to power accuracy up a vertical line, not to assume a radial curve convergence rate. Two fresh crossing martingales estimate the driving increments. A one-sided angular inequality controls visits to the reflecting end, without identifying a lattice local time. Finally a smoothed **mesoscopic** conformal-radius test and circuit coupling transfer the pole of the transform to the microscopic arm.

## 2. Exploration with white exterior

Write all domains as open interiors of unions of closed tiles. Mark every tile outside $U$ white and wired. Write $Q$ for these exterior tiles together with all white tiles connected to them. Delete $Q$ and all their neighbors. Let $U_*$ be the remaining component containing zero, empty if zero is deleted. Put
$$
         T=\log(R/\operatorname{crad}_0 U_*),
$$
infinite in the empty case.

We describe an exploration computing $U_*$. Keep the component still containing zero, initially $U$. Its boundary edges have the colors of the outside tiles abutting them. The state has one white arc, followed by one black arc in counterclockwise order, allowing empty arcs. The tip is a boundary vertex at which the white arc starts. When all edges are white we maintain a specified tip (arbitrary initially); when all are black we stop. Write $W$ for the angle of the tip in conformal coordinates, using the map $p$ of the **current** domain to the disk taking zero to zero with positive derivative. Write $x\in[0,2\pi]$ for the angular length of the black arc. Thus the other mark, the start of the black arc, has angle $q=W-x$ modulo $2\pi$.

Reveal the tile $P$ just inside the first white boundary edge after the tip. Delete $P$, keeping only the component containing zero. If zero is deleted we stop with the empty domain. Otherwise one old interval $[a,b]$ of the boundary containing the tip is replaced by a single arc $[a',b']$ along $P$; primes signify the new domain, so $a,a'$ refer to the same physical endpoint, and similarly $b,b'$. Intervals here go counterclockwise. Indeed, the interior neighbors of $P$ form runs around it, within each of which consecutive neighbors are adjacent. Two different runs are separated in the deleted domain by a crosscut of the old domain through $P$ joining interior points of exterior edges of $P$ in the two intervening gaps. Hence each component has one run. Each has connected complement (the removed tile joins the old exterior, and the other runs touch it), and is again a Jordan hexagonal domain; boundary branching cannot occur because only three tiles meet at a vertex. Its remaining old boundary is the single complementary arc.

The new arc has the color of $P$. Choose the new tip at $a'$ if white, $b'$ if black. This preserves the stated arc order, even if one old color is swallowed entirely. In particular, if black has disappeared in a white step, the specified tip for the all-white state is $a'$. These rules also work at the endpoints of a swallowed interval. The interior is fresh at every step: the algorithm uses only exposed colors, the other components are discarded without testing them, and all retained boundary edges adjoin exterior or exposed tiles. Each revealed tile belongs to $Q$ or is adjacent to $Q$, since the white edge used in the choice abuts a wired or already connected white tile. If the exploration stops with all edges black, no exterior white connection enters the terminal component and no tile of it is adjacent to $Q$. Thus the terminal domain is exactly $U_*$: a path from zero avoiding $Q$ and its neighbors could not have been discarded in any step. This also proves the identification when zero is removed.

## 3. Small increments and the one-sided endpoint

In the rest of the argument $R$ is the initial conformal radius, sufficiently large. Consider one step with current domain $D$ of conformal radius $m\ge R^{1/2}/2$, next domain $V$, and log loss $\delta=\log(\operatorname{crad}_0 D/\operatorname{crad}_0 V)$. By Koebe the tile $P$ is far from zero. With $e=C R^{-1/8}$ for an absolute $C$:

* The old deleted and new added arcs each have angular length at most $e$. In fact Brownian motion from zero has to hit $P$ before or at exit from $D$ to see either arc, since it cannot get to another component without this hit. The probability is $O(m^{-1/2})$ by Beurling, using the connected exterior reaching $P$. Angular measures on any retained subarc differ by at most $e$ by the same coupling.
* $0\le\delta\le C e$. By the Green-function difference at zero this loss is the expectation of $-\log|p_D(B_{\tau_V})|$ for Brownian motion started at zero, which vanishes on the common boundary. On $P$ it is $O(e)$ by the tile estimate of CARDY §2 since $P$ touches the boundary. This also follows by subtracting the two Green functions with the same logarithmic singularity and taking the value at zero.

For precision on angle shifts, put $F=p_D\circ p_V^{-1}$. Schwarz's lemma and the Herglotz formula give
$$
       \log(z/F(z))=\int \frac{e^{it}+z}{e^{it}-z}\,d\lambda(t),
       \qquad \lambda\ge0,\qquad \lambda(\partial\mathbb D)=\delta.
                                                                    \tag{2}
$$
The logarithm equals $\delta$ at zero. It is continuous to the circle and $\lambda$ is supported on the new arc (the boundary real part is zero elsewhere). A point of the retained arc changes angle from $v$ to $v'$ with
$$
                    v'-v=\int\cot((v'-t)/2)\,d\lambda(t).           \tag{3}
$$
Use continuous lifts on that arc as given by (2). In particular $|v'-v|\le C e$ throughout: this holds opposite the new arc by (3), then everywhere by the angular-measure comparison. Take limits from the retained arc at endpoints. The two tips also differ by at most $C e$ on these lifts, as they lie on the short arcs.

Take $a\le W\le b$ on the short old interval. At the left endpoint $a'\le a$, by (3) just before the new interval, where the cotangent has negative sign. The same sign holds for a retained mark just clockwise of $a$. It follows, for a fixed small $x_0>0$, that while $0\le x\le x_0$,
$$
                            x'-x\ \ge\ W'-W .                       \tag{4}
$$
Indeed if $q=W-x$ is retained strictly before $a$, then $q'\le q$ by (3); if $a\le q\le W$, then $q'=a'\le a\le q$, including an all-white reset. Here the black length remains small and these comparisons are in the same chart, not modulo an unrecorded turn. In either case $|x'-x|\le C e$ in this region.

## 4. Blocks and crossing martingales

Fix a sufficiently small $p>0$, and put
$$
      u=R^{-p},\qquad \epsilon=u^{1/10},\qquad t_*=\tfrac12\log R.
$$
Take $e=o(u^3)$ and $R^{-\beta/2}=o(u^3)$, where $\beta$ is from CARDY (1). At block boundaries keep the elapsed log loss $t$ since the initial state. Start another block only if $t<t_*$ and $2\pi-x>\epsilon$. The block ends at the first step with either its log loss $\Delta\ge u^2$ or its total signed tip displacement $w$ satisfying $|w|\ge u$. Use the small continuous lifts above and let the block finish before testing the global cuts again. Then
$$
          0\le\Delta\le 2u^2,\qquad |w|\le2u.                       \tag{5}
$$
In particular §3 applies throughout.

Here are details ensuring that no earlier termination interferes. If a boundary mark with initial angle $v$ is at shorter angular distance $d\ge K u$ from the starting tip $W$, with $K$ a sufficiently large absolute constant, it survives throughout the block. Its change is
$$
          v_{\rm end}-v=\cot((v-W)/2)\Delta+O(u\Delta/d^2).          \tag{6}
$$
Before first displacement $d/4$ it cannot be deleted, by the small-arc estimate. Its single-step displacement is then bounded by $C\delta/d$ from (3), including the step of a potential first displacement. Summing gives at most $2Cu^2/d<d/4$, closing the induction. Replacing the kernel in (3) by its initial value costs $O(u/d^2)$ per unit log loss. This also works on every partial segment of the block with the tip displacement bound enlarged to $4u$ and $K$ chosen accordingly.

For $x\ge K u$ at block start, the other mark survives, so with $d=\min(x,2\pi-x)$,
$$
        \Delta x:=x_{\rm end}-x=w+\cot(x/2)\Delta+O(u\Delta/d^2).   \tag{7}
$$
In particular $|\Delta x|\le C u$ on all partial blocks. For $x<K u$, use (4) and the single-step bound until first reaching $K u$, then the partial-segment version of (6) from that point. Thus the entire block stays at $x=O(u)$ and $\Delta x\ge w$. In particular neither case permits stopping with all black before the block ends. The radius excludes removal of zero; and since each step deletes a tile, a block must finish.

Conditional on any starting history of a block, we claim
$$
       |\mathbb E w|+|\mathbb E(w^2-6\Delta)|\le C u^3,\qquad
                            \mathbb E\Delta\asymp u^2.             \tag{8}
$$
For this use auxiliary triples of boundary vertices $b,c,d$ with disk angles at offsets from $W$ within $O(e)$ of
$$
          (\pi/2,\pi,3\pi/2)\qquad\text{and}\qquad
          (\pi/2,\pi,4\pi/3).
$$
Existence follows from CARDY §2. We also denote their angles by $b,c,d$. Both triples persist throughout, separated uniformly by (6).

For each triple consider the conditional white crossing probability in the fresh domain from $[\text{tip},b]$ to $[c,d]$, via boundary **edges**. This is an exact martingale up to the block end. To see this, the tile exposed at the next step is on the starting arc, and the three auxiliary marks are well away from the deleted interval. If the tile is black, a successful crossing must use the surviving portion of the starting arc, now starting at $b'$ of §2 (the right endpoint of the replacement, not the auxiliary vertex $b$). A lost component cannot reach the opposite arc except through the deleted tile. If white, that tile already touches the starting arc, and all contacts with it on the new arc are available, so the effective starting arc begins at $a'$. Equivalently, follow a successful path from its last use of $P$ if it used it, and conversely append $P$ to a new path starting on the replacement. This argument does not impose any colors at the auxiliary marks; the true other mark $q$ is irrelevant.

By CARDY (1) and bounded stopping, for either triple,
$$
 \mathbb E\Phi(W+w,b_{\rm end},c_{\rm end},d_{\rm end})
                     -\Phi(W,b,c,d)=O(R^{-\beta/2}),
$$
where $\Phi$ is Cardy's crossing formula. Explicitly, writing
$B=\cot((b-W)/2)$ and similarly $C,D$, we have
$$
 \Phi=G(y),\quad y=\frac{C-D}{B-D},\quad
 G'(y)=c_0[y(1-y)]^{-2/3},\quad G(0)=0,\quad G(1)=1.
$$
This is the Schwarz–Christoffel form. Direct differentiation gives
$$
  \Phi_W\ne0,\qquad \frac{\Phi_{WW}}{\Phi_W}=\frac{B+C+D}{3},
  \qquad 3\Phi_{WW}+\sum_{v=b,c,d}\cot((v-W)/2)\Phi_v=0.
$$
Indeed $y_W/y=(C-B)/2$ and $(1-y)_W/(1-y)=(C-D)/2$. Taylor expansion using (5) and (6) now yields
$$
           \Phi_W\mathbb E w+
             \tfrac12\Phi_{WW}\mathbb E(w^2-6\Delta)=O(u^3).
$$
The two rows are uniformly invertible because the displayed derivative ratios differ by a fixed amount. This gives the first assertion of (8); the second follows from $w^2+\Delta\ge u^2$ and (5). In particular the expected number of blocks is $O((1+t_*)u^{-2})$ by summing the expected log losses.

## 5. Occupation near zero

Index block starts by $j$; write $x_j,t_j$ for their states, and sum only over blocks actually used. We have
$$
          \mathbb E\sum_j \frac{u^2}{x_j\vee u}\le C(1+t_*).       \tag{9}
$$
Choose a bounded nondecreasing test function $\psi$ on $[0,2\pi]$ with
$$
                  \psi'(x)=\min\{x/(2K u),1\}\chi(x),
$$
where $\chi$ is a fixed smooth nonnegative cutoff equal to one up to a small $c<x_0/4$ and zero from $2c$ onwards. At $x\le K u$, (4) gives $\Delta x\ge w$ and (8) gives $\mathbb E(w_+)^2\gtrsim u^2$: indeed $\mathbb E|w|\ge\mathbb E w^2/(2u)\gtrsim u$ and $\mathbb E w=O(u^3)$. By convexity in this region and the additional quadratic increment at positive $w$ (since $x+w\le 2K u$), the expected increase of $\psi$ is at least
$$
                 \psi'(x)\mathbb E w+
                    \mathbb E(w_+)^2/(4K u)\ \gtrsim\ u .
$$
For $K u<x\le c/2$, use convexity, $\psi'\ge1/2$, (7), (8) and $\cot(x/2)\gtrsim 1/x$. The expected increase is at least $c' u^2/x$, taking $K$ large so that the error $C u\Delta/x^2$ is absorbed. Elsewhere it is at least $-C u^2$ by (7), (8) and a bounded second derivative away from zero (and the function is constant well before $2\pi$). Telescope and apply the block count bound. This proves (9).

## 6. The transform

For $\operatorname{Re}s=1$ let $f=f_s$ solve
$$
      3f''+\cot(x/2)f'=sf,\qquad f'(0)=0,\qquad f(2\pi)=1.         \tag{10}
$$
With $z=\sin^2(x/4)$ take
$$
     f_s(x)=\frac{{}_2 F_1(A,B;5/6;z)}
                         {{}_2 F_1(A,B;5/6;1)},\qquad
     A,B=1/3\pm\sqrt{1/9-4s/3}.
$$
Substitution gives (10); the exponent difference at $1$ is $1/6$. Gauss summation and the gamma reflection identity give
$$
             f_s(0)=\frac{1}{2\cos(\pi\sqrt{1/9-4s/3})}.            \tag{11}
$$
The denominator is nonzero on the chosen line.

We record derivative bounds uniform on that line with $M=1+|s|$. Write $p_0(x)=\sin^{2/3}(x/2)$; then $(p_0 f')'=s p_0 f/3$. The same divergence operator applied to $|f|^2$ is nonnegative, so $|f|$ is nondecreasing and at most one. Integration from zero gives
$$
 \begin{array}{ll}
 |f'|\le C M x,\quad |f''|\le C M,\quad |f'''|\le C M^2/x
             & (0<x\le 1),\\
 |f^{(i)}|\le C M^2(1+(2\pi-x)^{-3}),\quad i=1,2,3
             & (1\le x<2\pi),\\
 |1-f(2\pi-v)|\le C M v^{1/3} & (0\le v\le1).
 \end{array}                                                       \tag{12}
$$
Indeed near the right endpoint $|f'|\le C M(2\pi-x)^{-2/3}$, and the higher derivative bounds on both sides follow by (10) and its derivative.

The conditional drift of $e^{-s t_j}f_s(x_j)$ over a block has absolute value bounded by
$$
           C M^4\left(\frac{u^3}{x_j\vee u}+u^3\epsilon^{-4}\right).
                                                                    \tag{13}
$$
For $x\le K u$ this follows from $x_{\rm end}=O(u)$, (12) and $\Delta=O(u^2)$. For $x>K u$, set $d=\min(x,2\pi-x)$ as in (7). The changes along the Taylor segment have distance at least $d/2$ from the endpoints, for $K$ large. By (7) and (8),
$$
 \begin{aligned}
  \mathbb E\Delta x&=\cot(x/2)\mathbb E\Delta+O(u^3+u^3/d^2),\\
  \mathbb E(\Delta x)^2&=6\mathbb E\Delta+O(u^3+u^3/d).
 \end{aligned}
$$
The main terms cancel against $-s f\,\mathbb E\Delta$ by (10). Near zero the first error is multiplied by $O(M x)$, the second by $O(M)$, and the third-order spatial remainder is $O(M^2u^3/x)$. Near $2\pi$ use the sharper first derivative bound just given, $|f''|\lesssim M(1+(2\pi-x)^{-5/3})$ from (10), and (12), with $2\pi-x\ge\epsilon$. The discount contributes a second-order error $O(M^2 u^4)$ and a cross term bounded by $C M u^3\sup|f'|$ on the segment. This gives (13).

Summing (13) by (9) and the block count bound costs at most $C M^4(1+t_*)u\epsilon^{-4}$. At the stopping boundary $t\ge t_*$ both the discounted value and the final transform have modulus at most $R^{-1/2}$, using $e^{-s\infty}=0$. In the other case the remaining white boundary interval has angular length at most $\epsilon$. We claim that, conditionally, except on an event of probability $O(\epsilon^{c_1})$, the future log loss is at most $C\sqrt\epsilon$. Indeed, in the disk chart at this stopping state, every further white revelation is reached from that interval by a white path of fresh tiles; every black revelation abuts that interval or one of those whites. This follows by tracing the white boundary edges used in successive choices. By CARDY §3 (4) the probability of such a white path from distance $2\epsilon$ or less from the tip to distance $\sqrt\epsilon$ is at most $C\epsilon^{c_1}$. The chart has conformal radius at least $R^{1/2}$ in physical units, so the lemma's scale condition holds by the choice of small $p$. By the tile bound, off this event all the deletions of **revealed** tiles are within $2\sqrt\epsilon$ of the tip in this chart. Thus the connected disk of radius $1-3\sqrt\epsilon$ around zero is retained throughout, irrespective of discarded components. Monotonicity of conformal radius proves the claim.

Using (12) and $|1-e^{-s v}|\le M v$ for $v\ge0$, we have proved, for some absolute $c>0$,
$$
 \left|\mathbb E e^{-s T}-\frac{1}{2\cos(\pi\sqrt{1/9-4s/3})}\right|
             \le C (1+|s|)^4 R^{-c},\qquad \operatorname{Re}s=1 . \tag{14}
$$

## 7. A mesoscopic event weight

Fix a nonnegative smooth function $h$, not identically zero, supported on $[-1,1]$. Let $a=5/48$, $\ell=R^{1-\gamma}$ with $\gamma>0$ sufficiently small and fixed, and define
$$
     Z_\ell(U)=h\left(\log(\ell/\operatorname{crad}_0 U_*)\right)
$$
with value zero for the empty domain. Write $H(s)=\int_{\mathbb R} e^{s v}h(v)\,dv$. By Fourier inversion and (14),
$$
 \mathbb E Z_\ell(U)=\frac{1}{2\pi i}
   \int_{\operatorname{Re}s=1}
       \frac{H(s)(R/\ell)^s}{2\cos(\pi\sqrt{1/9-4s/3})}\,ds
                         + O((R/\ell)R^{-c}).
$$
Indeed $Z_\ell=h(T-\log(R/\ell))$ and $H$ decays faster than any inverse power vertically on fixed strips. Move the line to $\operatorname{Re}s=-1$. The reciprocal cosine is meromorphic in $s$ with no branch cut and is bounded for large imaginary part in the strip. The only pole crossed is at $s=-a$ with residue $3/(8\pi)$ for (11). The new integral is $O(\ell/R)$. Thus for $0<\gamma<c/(1+a)$, and some $\eta_1>0$,
$$
       \mathbb E Z_\ell(U)= k(\ell/R)^a(1+O(R^{-\eta_1})),
            \qquad k=\frac{3H(-a)}{8\pi}>0.                         \tag{15}
$$
This holds also for another domain of conformal radius $R'\in[R/3,3R]$ with the **same** $\ell$ and with $R'$ in place of $R$ on the right, by the same error bounds.

## 8. From the smoothed weight to the site event

Let $U,U'$ have conformal radii $R,R'\in[R/3,3R]$, where $R$ still denotes the first radius. Both contain a lattice graph ball $B_{c_2R}$ by Koebe. Write $B_j$ for graph balls, $\pi(j)$ for the zero-to-layer-$j$ arm probability, and $\pi(i,j)$ for the probability of a white path from layer $i$ to layer $j$ within that annulus. Integer parts are understood. We use ordinary RSW and quasi-multiplicativity (attach the two arms by circuits and crossings at a bounded number of intermediate scales). In particular LSW gives
$$
     \pi(j)=j^{-a+o(1)},\qquad
     \pi(L,c_2 R)\asymp \frac{\pi(c_2 R)}{\pi(L)}
                    =(L/R)^{a+o(1)}                              \tag{16}
$$
when $L=\lceil100\ell\rceil$, since $\log(R/L)\sim\gamma\log R$. No rate in the exponent is needed.

In each domain condition on $A=\{Q\cap B_L\ne\varnothing\}$, indicated as $A_U$ if needed. This event tests only layers of index at least $L$, by stopping at first entry. It is necessary both for the site arm event of (1) and for $Z_\ell\ne0$. For the latter, a nonempty $U_*$ with radius at most $\exp(1)\ell$ has a boundary point at Euclidean distance at most $\exp(1)\ell$ from zero. Across a nearby boundary edge lies a tile of $Q$ or a neighbor of one, so the graph ball of radius $L$ meets $Q$.

We detail the circuit coupling of these two conditional laws; see [Kesten](https://doi.org/10.1007/BF00776239) and [Garban–Pete–Schramm, Proposition 5.2](https://arxiv.org/pdf/1008.1378#page=69) for this method. We can obtain a common white circuit surrounding $B_{2L}$, connected to the exterior in each domain, and identical configurations on its inside, except with probability at most
$$
                               C(L/R)^b                            \tag{17}
$$
for some absolute $b>0$. Even on failure the bits in $B_{L-1}$ are untouched.

Indeed in each of $m_0\asymp\log(R/L)$ disjoint blocks of annuli between $B_{2L}$ and $B_{c_2R}$ take an outer search annulus of large fixed aspect and a trial annulus $[j,2j]$ deeper in, with the search annulus surrounding $B_{16j}$ and inside $B_{d-1}$, $d/j$ a fixed large factor. Use fixed margins between blocks and work from outside in. Search for the outermost surrounding white circuit $\Gamma$ in a search annulus, revealing it and its exterior but not its strict interior. Here and below circuits are simple lattice polygons about zero. The outermost circuit in a prescribed annulus is determined without looking strictly inside it: the exterior envelope of intersecting surrounding white circuits is white, and a larger circuit than a given one is detectable by exterior arcs together with the given circuit. Under $A$ any such circuit is joined to the exterior since a successful path must meet it. Given the exterior record including $\Gamma$, its interior is product percolation conditioned on reaching layer $L$ from $\Gamma$. This factorization holds also after earlier exterior records; outside connection and inside reach suffice by whiteness of the entire circuit.

Under this interior law the distribution of the outermost white circuit $\sigma$ in $[j,2j]$ dominates, uniformly in $\Gamma$, a fixed positive constant times the subprobability
$$
   \lambda_j(\sigma)=
     \frac{\mathbb P(\sigma\text{ outermost in }[j,2j],\
                         L\leftrightarrow d)}{\pi(L,d)}.
$$
Here $L\leftrightarrow d$ is the annular white arm. Total mass is bounded below by RSW and Harris. The interior-law denominator for reaching $\Gamma$ is at most $C\pi(L,d)$ by quasi-multiplicativity, since layer $8j$ must be reached. Its numerator for a prescribed trial circuit is at least the numerator displayed: an unrestricted path to $d$ must meet $\Gamma$ on the way, and forcing $\Gamma$ white does not alter the trial annulus. The segment to first touch suffices. This proves the domination.

Whenever both searches succeed, couple the trial circuits using this common submeasure. Upon agreement use the same interiors, which have the same conditional law by the circuit factorization. Otherwise complete the records only through this block in each conditional marginal and continue; in particular do not expose any part of a deeper block. Formally the coupling first samples search records, then pairs the two trial variables from their conditional laws, then samples the rest of the passed layers given those records. Agreement choices require no interior data. If a search fails, its annulus alone suffices to detect that failure. In each marginal, more than a quarter of all searches failing has probability exponentially small in $m_0$ by disjointness and RSW at product measure (take the search aspect large), then Harris since that event is decreasing and $A$ increasing. Count these failures on the completed configuration even if the procedure stops early. Except for this error, no agreement requires at least $\lfloor m_0/2\rfloor$ failed paired attempts, costing at most $(1-c_3)^{\lfloor m_0/2\rfloor}$ by successive conditioning. This proves (17).

On agreement both the zero arm and $Z_\ell$ coincide. Indeed $Q$ inside the common circuit is determined by connections to it; the deletion of the circuit and its neighbors confines the zero component to the inside, and all required adjacency tests there agree. Therefore
$$
 \begin{aligned}
 |\,\pi_U/\mathbb P(A_U)-\pi_{U'}/\mathbb P(A_{U'})\,|
                         &\le C\pi(L)(L/R)^b,\\
 |\,\mathbb E[Z_\ell(U)\mid A_U]-\mathbb E[Z_\ell(U')\mid A_{U'}]\,|
                         &\le C(L/R)^b .
 \end{aligned}                                                     \tag{18}
$$
For the first line even on failure a site arm requires an independent arm from zero to layer $L-1$, of probability comparable to $\pi(L)$. Each normalized site probability is at least $c_4\pi(L)$: given $A$, require also a white circuit in $[1.2L,1.5L]$ and an arm from zero to $2L$, and use Harris and RSW. For the second line decrease $b$ if necessary. By (15), (16) and $\mathbb P(A_U)\le\pi(L,c_2 R)$, the conditional mean is at least $c_5(L/R)^{b/2}$ for large $R$, and similarly for $U'$. Thus both comparisons are relative with power errors. Dividing to cancel the conditioning probabilities and invoking (15) gives
$$
        \frac{\pi_U}{\pi_{U'}}=
             (R'/R)^a(1+O(R^{-\eta_2}))                           \tag{19}
$$
for an absolute $\eta_2>0$.

Take as reference domains the graph balls of radii $2^k$. Their conformal radii are $c_H 2^k+O(1)$, with $c_H$ the conformal radius of the regular hexagon of circumradius one, by containment between two such hexagons with circumradii $2^k\pm O(1)$. Their boundary tiles are exactly the outer layer. Successive logarithms of $R^a\pi_U$ differ by $O(2^{-k\eta_2})$, so they converge to a finite real number with the same error order. Exponentiating and comparing every large $U$ to one reference domain proves (1).

For Euclidean radius, take all tiles with centers at distance at most $r$. These form a simply connected domain: centers can step inward toward zero, and centers outside can step outward to infinity. The domain lies between concentric disks of radii $r\pm O(1)$. A path reaching distance $>r$ gives an arm to this boundary, and an arm to the analogous boundary at $r+2$ reaches distance $>r$. This proves the stated Euclidean consequence, with $c_*$ and possibly a decreased power. For a cluster of either color at zero rather than the white arm, use color symmetry.
