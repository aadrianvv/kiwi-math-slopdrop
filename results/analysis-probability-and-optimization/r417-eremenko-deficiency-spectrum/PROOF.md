# The critical deficiency exponent and the universal integral means spectrum

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r417.md). This is not peer review or formal verification.

Companion to [the explicit polynomial construction](CONSTRUCTION.md). This gives the critical **power** in the decay question; the [endpoint companion](ENDPOINT.md) proves summability at that power.

## 1. Result

Let $B(t)$ denote the universal integral means spectrum for **bounded univalent** maps of the disk:
$$
 B(t)=\sup_\phi\limsup_{s\downarrow0}
 \frac{\log \int_0^{2\pi} |\phi'((1-s)e^{i\theta})|^t\,d\theta}{\log(1/s)} .
$$
For $0\le t\le2$ put $\Pi(t)=B(t)-t+1$. We will prove that the critical exponent $p_*$ is given by
$$
 \boxed{\quad \Pi(1+p_*)=p_*,\quad\text{equivalently}\quad B(1+p_*)=2p_* .\quad}
 \tag{1}
$$

**Theorem.** Let $p_*$ be the unique solution of (1) in $[0,1]$.

* For every nonconstant entire function $f$ of finite order,
$$
 \sum_{a\in\mathbb C} \delta(a,f)^p<\infty\qquad (p>p_*).
 \tag{2}
$$
* Given $0<p<p_*$, any $\rho>1/2$, and any sequence of distinct complex numbers $a_k$, there are $A<1/p$ and an entire $f$ with
$$
 T(r,f)\asymp r^\rho,\qquad \log M(r,f)=O(r^\rho),\qquad
 \delta(a_k,f)\ge c k^{-A}\quad (k\ge1).
 \tag{3}
$$
The lower construction also works for the minimal-type entire targets of [the companion](CONSTRUCTION.md); the upper theorem here concerns **constant** targets.
* The same critical exponent holds in [Eremenko's 2008 Problem 3](https://www.math.purdue.edu/~eremenko/dvi/potvd.pdf#page=2). Namely, for a subharmonic $u\not\equiv-\infty$ on $1<|z|<2$ let $D_k$ be disjoint open sets, each a union of components of $\{u<0\}$. Put
$$
 d_k=\inf_{1<r<2}\int_{\theta:\ re^{i\theta}\in D_k} -u(re^{i\theta})\,d\theta .
 \tag{4}
$$
Then $\sum d_k^p<\infty$ for $p>p_*$, whereas for $0<p<p_*$ there are examples with bounded $u$ and $d_k\ge c k^{-A}$ for some $A<1/p$.

Compare Lewis–Wu, *On conjectures of Arakelyan and Littlewood* (1988), and [Eremenko (1992), (1.3)–(1.5) and the discussion of A and B](https://arxiv.org/pdf/math/9207214#page=2). We use the classical connection to harmonic measure, in particular the Whitney-cube method of [Beliaev–Smirnov, *On Littlewood's constants*, §2](https://www.unige.ch/~smirnov/papers/littlewood-j.pdf#page=4). The moment $1+p$, rather than $1$, comes from enforcing a deficiency on every circle. Two points of the proof are a finite-size reduction to polynomial dynamics for the **upper** bound, and converting a packing into many repeatedly usable full-projection families for the **lower** bound. The equal-radius disk intermediary predates this argument: see [Makarov, *Fine structure of harmonic measure*, §5, Theorem 5.1 and (5.2)](https://www.math.caltech.edu/papers/fine.pdf#page=38). The general harmonic-measure spectrum comparison is independently credited to Beliaev–Binder–Jones–Smirnov in [Binder–Ivrii–Prause–Smirnov, p. 5 and reference [9]](https://arxiv.org/pdf/2610.23853#page=5); we make no priority claim for that comparison. The critical deficiency power and the simultaneous prescribed-value construction are the claims here. The proof does not assume the unpublished general-domain comparison.

**Normalizations.** $B$ is convex by Hölder, $B(0)=0$, $B(2)\le1$ by the area integral and monotonicity of radial means, and $\Pi$ is nonincreasing by $|\phi'|\le C_\phi/s$ on these circles. Also $B(1)\ge0$. This proves existence and uniqueness, with $p_*\le1/3$. Positivity follows already from (2) and [the explicit construction](CONSTRUCTION.md).

For nonnegative $t$ we equivalently take the supremum over conformal maps of the disk onto sphere domains with a simple pole at zero. Indeed, from a bounded map take the reciprocal after subtracting its value at zero; derivative moduli remain comparable near the circle. Conversely if $\phi$ has a pole at zero, choose two distinct finite omitted values $a,b$. There are two since the image is a hyperbolic simply connected domain. Form $g=\sqrt{(\phi-a)/(\phi-b)}$ with $g(0)=1$. It is univalent and omits a neighborhood of $-1$ since the image is disjoint from its negative. Thus $1/(1+g)$ is bounded univalent. Near the unit circle $\phi$ is bounded, and the derivative modulus of this last map dominates $c_\phi|\phi'|$, since
$$
 |\phi-a|^{1/2}|\phi-b|^{3/2}|1+g|^2
 \le 2|\phi-a|^{1/2}|\phi-b|^{1/2}(|\phi-a|+|\phi-b|).
$$
The pole normalization is the class of [Binder–Makarov–Smirnov (BMS), pp. 346–348](https://www.unige.ch/~smirnov/papers/bms-j.pdf#page=4). Changing the preimage of the pole by a disk automorphism does not change the exponent: a circle of depth $s$ maps to a curve of comparable depth with comparable arclength parametrization; on radii of comparable depth at each angle the derivatives are comparable by local univalent distortion, and the angular reparametrization has derivative bounded above and below near the circle.

**Optional numerical consequences.** Taking [Beliaev's computer-assisted bound $B(1)>0.23$](https://arxiv.org/pdf/0710.4175#page=5) gives $p_*>23/177$ by convexity. Taking also [Binder–Ivrii–Prause–Smirnov, Theorem 1.1 (2026 preprint)](https://arxiv.org/pdf/2610.23853#page=3), whose notation for this bounded spectrum is $B_b$, gives $p_*<3-2\sqrt2$ by strict comparison with $t^2/4$ at $t=4-2\sqrt2$. Neither numerical input is needed for the identity or the theorem.

## 2. Equal disks and polynomial pressure

Consider a finite collection of closed disks of radius $r\ll1$ with centers $z_i$ in the unit disk, separated by at least $10r$. Let $K$ be their union, $G=G_K$ the Green function with pole at infinity, extended by zero, and $\omega$ harmonic measure from infinity. Write $\omega_i$ for the mass of disk $i$. We use the standard relations
$$
 G(z)=\int\log|z-a|\,d\omega(a)-\log\operatorname{cap} K,\qquad
 \Delta G=2\pi\omega.
$$
In particular, in coordinates scaled to disk $i$,
$$
 \frac1{2\pi}\int_0^{2\pi}G(z_i+ur e^{i\theta})\,d\theta
 =\omega_i\log u\qquad (1\le u\le4).
 \tag{5}
$$
By Harnack on the circle $u=2$ and comparison in the annulus with multiples of $\log u$, we have $G\asymp\omega_i(u-1)$ for $1<u\le 2$. Also for $1\le u\le1+c_0$ with absolute $c_0>0$,
$$
 \partial_u G\asymp\omega_i,\qquad
 |\nabla_z G|\le C\omega_i/r.
 \tag{6}
$$
Indeed the normal derivative at one has those bounds by comparison, and the derivative estimates continue to a uniform collar by odd harmonic reflection across the circle and interior estimates up to second order. Deleting other disks only increases each remaining $\omega_i$ by Green-function monotonicity and (5).

**Packing lemma.** For $1<t<2$, $q>0$ and $q>\Pi(t)$, one has, uniformly over these configurations,
$$
 \sum_i r^t \omega_i^q\le C_{t,q}.
 \tag{7}
$$

We give details because the bound is needed uniformly for configurations that can change with scale.

### 2.1. Rounding a logarithmic potential

Let $\tau$ be a probability measure supported in $|a|\le2$, $N$ a positive integer and $0<d<1/4$. There are $N$ points $a_j$ of its support, with repetitions allowed, such that uniformly at distance $\ge d$ from the support and with $|z|\le4$,
$$
 \left|\sum_{j=1}^N\log|z-a_j|-N\int\log|z-a|\,d\tau(a)\right|
 \le C\log^2(2/d).
 \tag{8}
$$
Use a dyadic subdivision of a square of side eight containing the support, assigning boundary points consistently, with leaves of side length $\le d/(10N)$. First replace $N\tau$ in each occupied leaf by one atom of the same mass at a support point there. This costs $O(1)$ in (8). Working upwards, at each parent keep integer parts and vary fractional parts in $[0,1]$, preserving all real moments through degree two, i.e. the six monomials $1,x,y,x^2,xy,y^2$. Until at most six fractional entries remain, move in a null direction to make at least one entry integral, freezing such entries. Each parent thus changes at most 24 entries by at most one since each child supplies at most six fractional entries. Finally round the at most six remaining fractions at the root to zeros and ones preserving the integer total.

For side length $\ell\ge d/10$, at most constantly many cells within $4\ell$ of $z$ cost $O(\log(2/d))$ each, since all points used lie on the original support. A cell at distance $R\ge4\ell$ costs $O((\ell/R)^3)$ by Taylor's theorem and the preserved moments; summing over dyadic distance ranges with $O((R/\ell)^2)$ cells per range costs $O(1)$ per level. For $\ell<d/10$ occupied cells are at distance at least $d/2$, so the latter sum costs $O(\ell/d)$ per level. The final rounding costs $O(\log(2/d))$. This proves (8).

### 2.2. From disks to a polynomial with escaping critical points

Suppose every mass is $\ge w$, with $r^C\le w\le1$ for a fixed $C$ and $r$ sufficiently small. Set
$$
 L=\log(1/r),\qquad N=\lceil L^3/w\rceil.
$$
Apply (8) to $\omega$ with $d=r^{C+2}$, and define
$$
 P(z)=e^{-N(\log\operatorname{cap}K+\kappa w)}
       \prod_{j=1}^N (z-a_j),\qquad F(z)=10+P(z).
$$
Here $\kappa>0$ is a sufficiently small absolute constant. Away from the $d$-neighborhood of the support, in $|z|\le4$,
$$
 \log|P|=N(G-\kappa w)+O_C(L^2).
 \tag{9}
$$
By (6) we can choose fixed $0<c_1<c_2<c_0/2$ such that on the concentric circles
$$
 |z-z_i|=r(1+c_j w/\omega_i),\qquad j=1,2,
$$
one has respectively $G\le\kappa w/2$ and $G\ge 2\kappa w$. These are at distance $\gg rw/\omega_i\gg d$ from the support. Thus $|P|<1$ in each inner circle and $|P|>100$ outside all the outer circles, including the boundaries in both statements, for small $r$. We used the maximum principle for $P$ and, on the exterior, for $1/P$ vanishing at infinity. Each inner circle contains a zero, since otherwise the minimum principle on the larger disk would contradict the inner estimate.

In every intervening collar the harmonic error in (9) has gradient $O_C(L^2\omega_i/(rw))$, by interior estimates on disks of radius comparable to $rw/\omega_i$ avoiding the $d$-neighborhood. This is $o(N\omega_i/r)$, so (6) gives
$$
 |P'/P|\asymp N\omega_i/r
$$
there. Consequently $F$ has no critical point in these collars, and at every critical point $|F|>8$. All critical points escape to infinity: $|F|>90$ for $|z|\ge2$, and Schwarz's lemma for $1/F$ at infinity yields $|F(z)|\ge45|z|$ there.

For each $|y|\le2$ the equation $F(z)=y$ has at least one root in each collar, by Rouché on its outer circle and exclusion on its inner disk. All these roots are simple, and at such a root in collar $i$ one has
$$
 |F'(z)|\le C' N\omega_i/r.
 \tag{10}
$$
This estimate gives a direct pressure lower bound. In fact if $M$ of the disks have $\omega_i\le W$, then starting with $y=2$ there are at least $M^n$ distinct $n$-fold preimages obtained by successive choices in those disks, since each preimage is again in $|z|<2$. The point $2$ lies in the basin of infinity and in no forward critical orbit (it is not critical by Gauss–Lucas for $P$, and all positive iterates of critical points have modulus $>8$). Thus by [BMS (1.10), (1.12), (1.16)](https://www.unige.ch/~smirnov/papers/bms-j.pdf#page=6), with degree $N$ and base-$N$ logarithms,
$$
 \log_N\left(M\left(\frac{r}{C'NW}\right)^t\right)
 \le \limsup_{n\to\infty} \frac1n\log_N
 \sum_{F^n(z)=2}|(F^n)'(z)|^{-t}
 \le \Pi(t).
 \tag{11}
$$
The last inequality is the published polynomial Cantor-set estimate; no assertion for arbitrary Julia sets is required.

### 2.3. Balancing the masses

It suffices first to show, for each fixed $C>0$ and $\xi>0$, that any $M$ disks having mass at least $w\ge r^C$ satisfy
$$
 M r^t w^{\Pi(t)}\le C_{\xi,t,C}r^{-\xi},
 \tag{12}
$$
provided $\Pi(t)\ge0$. If $\Pi(t)<0$, one can use zero instead of $\Pi(t)$ throughout (11)–(12) and the argument below. Delete all other disks, so these $M$ masses remain at least $w$. Fix $\sigma>0$ small. If at least half the remaining disks have mass $\le r^{-\sigma}w$, stop. Otherwise retain only the larger half in the sense of those with mass $>r^{-\sigma}w$, and increase the threshold to $r^{-\sigma}w$. Iterate with the new masses after deletion. Since masses are at most one, this takes at most $1+C/\sigma$ iterations. For the resulting threshold $w'\ge w$, at least $c_{C,\sigma}M$ disks have mass in $[w',r^{-\sigma}w']$ and **every** remaining disk has mass $\ge w'$. Apply (11) with this lower threshold defining $N$ and $W=r^{-\sigma}w'$. We obtain
$$
 M r^t (w')^{\Pi(t)}
 \le C_{C,\sigma,t} r^{-\sigma t} L^{3(t+\Pi(t))}.
$$
Choosing $\sigma t<\xi$ proves (12).

Finally choose $C$ so large that masses $\le r^C$ contribute $O(1)$ to (7) by the area bound $O(r^{-2})$ on the number of disks. For larger masses split into dyadic classes $[w,2w]$. Using (12) (increasing $C$ slightly) and the mass bound $M\le1/w$ gives
$$
 M r^t w^q \lesssim
 \min\{r^{-\xi}w^{q-\max(\Pi(t),0)},\ r^t w^{q-1}\}.
$$
For $w\le r^{t/2}$ use the first term with sufficiently small $\xi>0$; for $w>r^{t/2}$ use the second. Each gives a positive power of $r$, which absorbs the number of classes. This proves (7).

## 3. Upper bounds in the annulus and for entire functions

It suffices to prove the upper bounds for $p_*<p<1$, since increasing the power preserves summability. Choose $1<t<1+p$ so close to $1+p$ that $\Pi(t)<p$.

We may even replace the infimum in (4) by an essential infimum over $I=[4/3,5/3]$. Decompose $D=\{u<0\}$ into Whitney squares $Q$, with disjoint interiors and with distance to the complement comparable to the side length $\ell=\ell(Q)$. Each belongs to one component. Retain squares meeting the closed band of radii $I$. If necessary clip the larger squares to this band in the integrals below; only finitely many squares are larger than any fixed size and their total contribution is finite by local integrability.

For small $\ell$ and a fixed dyadic scale partition the retained squares into boundedly many families as follows. In each family the centers lie in a fixed small ball whose concentric fourfold enlargement is compactly inside the annulus, and they are separated by $C_0\ell$ for a sufficiently large fixed $C_0$. This uses a fixed finite cover and a bounded coloring by square separation. In each square take the concentric closed disk of radius $\ell/4$. Form $K$ from the disks in one family, and take their harmonic masses $\omega_Q$ as in §2. We claim
$$
 \int_Q -u\,dA\le C_u \ell^2\omega_Q .
 \tag{13}
$$
Indeed on the enlarged ball $u\le C_u G_K$ by comparison outside $K$: $u\le0$ on $K$, and $G_K$ is bounded below by a fixed positive constant on the outer boundary by comparison with a disk containing $K$. If $y$ is a nearest point of $D^c$ to $Q$, it lies in that enlarged ball and $u(y)\ge0$. On a disk about $y$ of radius $C_1\ell$ containing $Q$, the submean inequality bounds $\int_Q -u$ by the integral of $u^+$ over the disk. There $G_K\lesssim\omega_Q$ by (5) and Harnack on a sufficiently large fixed concentric circle around the selected disk, followed by the maximum principle inside. For this use (5) up to that larger factor, valid by the same radial mean formula as no other disk is present if $C_0$ is chosen sufficiently large in terms of $C_1$ and the Whitney constants. This proves (13).

Using subadditivity of the $p$-power and then Jensen on the radial projection of each square, of length $O(\ell)$, gives
$$
 \sum_k d_k^p
 \le C_{u,p}+ C_p \sum_{Q\ {\rm small}}
    \ell^{1-p}\left(\int_Q -u\,dA\right)^p
 \le C_{u,p}\left(1+\sum_Q \ell^{1+p}\omega_Q^p\right)<\infty .
 \tag{14}
$$
The last inequality uses (7) at each scale after fixed rescaling, with summable slack $\ell^{1+p-t}$. This argument works for any countable family in (4), and uses no continuity of $u$.

Here is the transfer to a finite-order entire function $f$. Polynomials give no positive deficiencies at finite constants, so take $f$ transcendental. Take $R_j\to\infty$ with $T(16R_j,f)\le C T(R_j,f)$, possible by finite order (otherwise iterate the reverse inequality with $C$ sufficiently large). With $L_j=T(R_j,f)$ put
$$
 u_j(z)=L_j^{-1}\log|f'(R_jz)|,\qquad
 v_{aj}(z)=L_j^{-1}\log|f(R_j z)-a|.
$$
For each $a$ these functions are uniformly bounded above on $|z|<4$ by the Poisson bound for $\log^+|f|$ and Cauchy's estimate. They do not collapse to $-\infty$ locally uniformly, as is seen by evaluating at $z=z_0/R_j$ with $f'(z_0)\ne0$ or $f(z_0)\ne a$, respectively. By subharmonic compactness we can take a subsequence converging locally in $L^1$ to subharmonic $u,v_a$, simultaneously for all finite deficient constants, which are at most countable. We have
$$
 u\le v_a.
$$
Indeed if $v_a(z)<b$, on a small disk about $z$ one has $v_{aj}<b$ for large $j$ by Hartogs' lemma. Cauchy's estimate on smaller disks then gives $u\le b$ there by convergence and the submean inequality. Let $b$ decrease.

On the open annulus the negative set of $v_a$ is a union of components of $\{u<0\}$. To see this, from a point where $v_a<0$ take any compact polygonal path in that component, starting at that point. At the start $|f(R_j z)-a|\le e^{-cL_j}$ for some $c>0$ by Hartogs' lemma. On the path and a small neighborhood of its endpoint, $|f'(R_j z)|\le e^{-c'L_j}$ for some $c'>0$, again by Hartogs' lemma. Since $\log R_j=o(L_j)$, integration gives exponential closeness to $a$ in that neighborhood, so $v_a<0$ at the endpoint. Also distinct constants cannot have a common point of strict negativity by the first estimate.

Finally for each deficient $a$, the angular mean of $v_{aj}^-$ at radius $s\in I$ is at least $\delta(a,f)-o(1)$ uniformly in $s$, by the definition and $T(sR_j,f)\ge L_j$. Local $L^1$ convergence gives the same lower bound without error for $v_a^-$ at almost every $s\in I$. On its negative set $-u\ge -v_a$. Apply the essential-infimum version of (14) with these disjoint negative sets to get (2).

## 4. Large disk packings from integral means

Fix $0<p<p_*$, $t=1+p$. We will use configurations at arbitrarily small $r$ with $M$ disks of radius $r$ separated as in §2, in a fixed unit ball, with harmonic masses at least $w$ and
$$
 M r^t w^p\ge r^{-\epsilon},
 \qquad
 \#\{i:z_i\in B(x,d)\}\le C M d^t\quad(r\le d\le 1)
 \tag{15}
$$
for some fixed $\epsilon>0$. Constants below can depend on $p$ and the map used to obtain these configurations, not on $r$.

Since $B(t)>2p$, choose a conformal map $\phi$ with a pole at zero as in §1 such that along a sequence $s\downarrow0$ the integral of $|\phi'|^t$ at radius $1-s$ exceeds $s^{-2p-\epsilon_0}$ for a fixed $\epsilon_0>0$. On the circle choose equally spaced points $\zeta_i$ at separation comparable to $s$ and put $x_i=\phi(\zeta_i)$, $b_i=s|\phi'(\zeta_i)|$. By the local distortion theorem and Koebe's quarter theorem,
$$
 \sum_i b_i^t\gtrsim s^{t-1-2p-\epsilon_0}=s^{-p-\epsilon_0},
$$
and the disks of centers $x_i$ and radii $c b_i$ are disjoint for a sufficiently small fixed $c$. Indeed they lie inside images of disjoint disks of radii a small multiple of $s$ about the $\zeta_i$. The $x_i,b_i$ are bounded, so by affine normalization assume the centers in the unit disk and $b_i\le1$. The terms with $b_i<s^2$ contribute $O(s^{2t-1})$. By dyadic selection, there are $M_0$ centers with $b_i\in[b,2b]$ for which
$$
 M_0 b^t s^p\ge s^{-\epsilon_0/2}.
 \tag{16}
$$

Let $G$ be the Green function of the image with pole at infinity, so $G(\phi(\zeta))=-\log|\zeta|$. On each disk $B(x_i,cb)$ above we may ensure $G\le2s$ by the preimage inclusion. At the image $y_i$ of the point of modulus $1-4s$ on the same ray as $\zeta_i$, $G(y_i)\ge4s$ and $|y_i-x_i|\le C b$ by distortion along a bounded chain. Retain a constant fraction of the centers mutually separated by at least $C' b$ with $C'$ sufficiently large compared with $C$; this is possible by the initial disjointness. Let $K$ be the union of the corresponding closed disks of radius $cb$, reducing $c$ if needed. Then
$$
 G_K\ge G-2s
$$
on the image domain outside $K$, by comparison (the logarithmic poles cancel and $G$ tends to zero on the image boundary). Thus $G_K(y_i)\ge2s$. By the same Harnack and radial mean comparison as in (13), $\omega_i\gtrsim s$.

For localization take a disk of radius $R\in[cb,2]$ maximizing the number of retained centers in it divided by $R^t$, using closed disks. Keep these centers and scale by $1/R$ after translation to the origin, so $r=cb/R$, with $M$ remaining centers. Their masses cannot decrease, and the second bound in (15) holds by maximality. Also $M r^t\gtrsim M_0 b^t$. Thus taking $w=c' s$ sufficiently small, (16) implies $M r^t w^p\gtrsim s^{-\epsilon_0/2}$. Since $r\gtrsim s^2$ and $M=O(r^{-2})$, $r\to0$ and the first bound of (15) follows after decreasing the exponent.

## 5. Making the projection uniform at a small cost

We use $Q=(0,1)^2$, $J=[0.2,0.8]$ and the 128 maps $S_{i,l}$ of [§1 of the companion](CONSTRUCTION.md). Recall that their closed child squares are disjoint in $Q$, in the band $Y\ge0.73$, their similarities are axis-parallel of ratio $1/64$, and for either $i=0,1$ the horizontal images of $J$ partition $J$. Let $L=\log(1/r)$ from now on.

Take a packing satisfying (15). Put $\kappa=1/20$. Rotate its centers by a common angle and scale by $\kappa$. Denote their horizontal projections after this operation by $x_i$. We can choose the angle so that the function
$$
 n(x)=\sum_i {\bf1}_{|x-x_i|\le\kappa r/8}
$$
is $\ge c Mr$ on a subset of $[-0.1,0.1]$ of length $\ge c$. Indeed its integral is $\kappa Mr/4$, and for a uniform random angle
$$
 \mathbb E\int n^2\le C\left(Mr+r^2\sum_{i\ne j}|z_i-z_j|^{-1}\right)\le C'(Mr)^2.
$$
The off-diagonal bound uses the probability $O(r/|z_i-z_j|)$ of projected overlap, then dyadic summation in (15) since $t>1$. Also $Mr\to\infty$ by (15). Choose an angle achieving this second-moment bound; the assertion follows from Cauchy–Schwarz, since the support is in $[-0.1,0.1]$.

Take all compositions of $d$ maps $S_{i,l}$, where $d$ is the least integer with $2^d\ge A_0 L$ for a large constant $A_0$. Call their squares leaves. **Inside each leaf**, in its normalized coordinates, translate the rotated scaled configuration by $(X_0,1/2)$ with $X_0$ uniform on $[0.1,0.9]$, independently from leaf to leaf. At each translated center put an axis-parallel square of side $\kappa r$. All these squares are disjoint, and inside their leaf they lie in the fixed rectangle
$$
 K_0=[0.035,0.965]\times[0.43,0.57]
$$
for small $r$. Let $T_j$ denote all the axis-parallel similarities from $Q$ to these squares **in the original parent coordinates**, of common ratio
$$
 h=64^{-d}\kappa r .
$$
Give each square an independent uniform color in a palette of size
$$
 K_1=\left\lfloor c_1 Mr/L\right\rfloor,
$$
with $c_1>0$ sufficiently small. We claim a realization exists with
$$
 \text{for each color, the horizontal images of $J$ under maps of that color cover $J$.}
 \tag{17}
$$

Indeed use a mesh of $J$ of spacing at most $h/20$, including its endpoints, with $O(1/h)$ points. Each mesh point has normalized coordinate in $J$ in at least $2^d$ distinct leaves (choose the binary digits arbitrarily). In each such leaf independently, the probability is at least $c'>0$ that at least $cMr$ centers are within horizontal distance $\kappa r/8$ of that coordinate: the allowed translations see all of $[-0.1,0.1]$ after taking the difference. Failure at all these leaves has probability at most $\exp(-c'2^d)$. In one successful leaf chosen before coloring, the probability some color is absent from the indicated centers is at most $K_1\exp(-cMr/K_1)$. Both bounds summed over the mesh are less than one in total for large $A_0$ and small $c_1$, since $M=O(r^{-2})$ and $64^d$ is polynomial in $L$. In a successful realization the distance $h/8$ to a chosen center in the parent projection can increase by $h/20$ and remain below $0.3h$, proving (17).

## 6. Harmonic access and iteration

From this point on use a **single** sufficiently small $r$ and its fixed configuration, repeating the entire family of $T_j$ in each child. For a word $v$ in these maps denote the composition by $T_v$, outermost map first. Its length $n$ is the number of full repetitions, **not** the number of preliminary levels $d$. Use the disks $B_s$ of radius $s$ centered at $(0.5,0.36)$ in $Q$ as in the companion. All $T_v\overline B_{0.34}$, including the root, are disjoint because the next group lies above $Y=0.73$ in the current coordinates.

For finite $N$, solve the Dirichlet problem on $Q$ minus the closed disks $T_v\overline B_{0.32}$ for $|v|\le N$, with the same nonnegative nonzero bump on the bottom of $Q$ as in [§2 of the companion](CONSTRUCTION.md) and zero on all remaining boundaries. Call the solution $H_N$. It is positive. We prove
$$
 \min_{\partial B_{0.34}} H_N\circ T_v\ge c_2 \gamma^{|v|},
 \qquad \gamma=c_3\gamma_0^d w/L
 \tag{18}
$$
with $c_2,c_3>0$ and $0<\gamma_0<1$ independent of $r,N$. This is the point where the harmonic masses of the disks, not merely their number, enter.

Use the anchor $a=(0.02,0.5)$ in the unit square. The initial $H_N(a)$ is bounded below by comparison on the fixed domain obtained by removing the root disk and all the first squares $S_{i,l}\overline Q$. In coordinates of any word $v$, $H_N\circ T_v$ at $a$ controls its minimum on $\partial B_{0.34}$ by Harnack on the same domain. In each of the $d$ preliminary levels inside this word square, access from $a$ to **each** next anchor $S_{i,l}a$ costs at most a fixed factor $\gamma_0$ in the lower bound. Indeed in current coordinates remove the root disk, all second-level closed squares $S_{i,l}S_{i',l'}\overline Q$, and all $S_{i,l}K_0$. These are disjoint compact obstacles strictly inside $Q$, so the remainder is a fixed connected open set containing $a$ and all $S_{i,l}a$. The removed sets cover all possible disks there, whether the next level is another preliminary subdivision or the leaf packing. Uniform Harnack comparison gives the assertion.

In the normalized leaf let $H$ denote the current harmonic function and $c_i$ the translated centers. Use temporarily the larger obstacles $\overline B(c_i,\kappa r)$ enclosing the squares of side $\kappa r$, and their Green function $G_0$ with pole at infinity, zero on these obstacles. Their harmonic masses are unchanged from (15). They lie within distance $0.06$ of $(X_0,1/2)$. On the circle of radius $0.075$ about this point, $H\ge cH(a)$ by uniform Harnack comparison outside the disk of radius $0.06$. Indeed the segment from $a$ to the leftmost point of that circle followed by either circular arc stays a fixed distance from the obstacles and the leaf boundary. Also $G_0\le C L$ there by comparison with a single disk of radius $\kappa r$. Hence
$$
 H\ge c H(a) G_0/L
$$
inside the circle outside the larger obstacles, by the maximum principle. At $c_i-2\kappa r$ in complex notation we have $G_0\ge c w$ by (5) and Harnack. A final Harnack chain along a horizontal segment from that point to the anchor of the corresponding child costs only a fixed factor. Indeed at scale $\kappa r$ all other squares are distant by separation; inside this square the normalized anchor has first coordinate $0.02$ whereas all removed disks there have first coordinate at least $0.1$ in child coordinates. This proves (18) by induction along the word.

By (15), (17), (18) and the choice $d=O(\log L)$,
$$
 K_1(h\gamma)^p \ \gtrsim\ M r^{1+p} w^p L^{-C_p}\ >\ 1
 \tag{19}
$$
once $r$ is sufficiently small. In particular $K_1\ge2$ and the exponent
$$
 A=\frac{\log(1/(h\gamma))}{\log K_1}
$$
is strictly less than $1/p$.

## 7. From this single configuration to both lower examples

We spell out the changes to [§§2–4 of the companion](CONSTRUCTION.md) to ensure that varying scales in the extraction of (15) do not introduce a loss in the deficiency exponent. Only **one** configuration satisfying (19) is used. Label each word by its sequence of colors, and index the color sequences by $k=1,2,\ldots$ in order of length (including the empty sequence). Then $k\asymp K_1^n$ for length $n$, with constants allowed to depend on the fixed configuration. By (17) each horizontal coordinate $X\in J$ admits, for every color sequence, a word $v$ with this label and $X$ in the horizontal image of $J$ under $T_v$. This is by successively pulling back the coordinate into $J$. Consequently the vertical section at $X$ inside $T_v B_{0.305}$ has length at least $0.02h^n$.

From (18) compare with the radial logarithmic barrier on $0.32\le s\le0.34$ and fill the removed disks by a small positive multiple of $\gamma^n(s^2-0.32^2)$ in their normalized coordinates, exactly as in §2 there. The outward derivative jump is nonnegative. This gives a subharmonic $H_N$ with $H_N\circ T_v\le-c\gamma^n$ on $B_{0.31}$ and $\ge c\gamma^n$ on the collar $0.33\le s\le0.335$ for all $n\le N$. Bounds are uniform in $N$ and the infinite-depth version is the decreasing limit. Use the alternating log-square copies and base sector of §3 there. Their placement only needs the projection interval $J$, and the above disk and collar locations where the base vanishes; neither has changed. For (4) take all integer translates and infinite depths, grouping the negative disks according to their labels in the annulus. The negative size $c\gamma^n$ times the angular width $\gtrsim h^n$ gives
$$
 d_k\gtrsim(h\gamma)^n\gtrsim k^{-A}
$$
on **every** radius, including shared projection endpoints.

For (3) use the positive translates and finite depths $N_j\to\infty$ as in §4 there. If $D$ is the total number of maps $T_i$, replace $(2b)^n$ by $D^n$ in the weighted cutoff estimate; the number of labels through depth $N$ is $\sum_{n=0}^N K_1^n$. For each fixed $N$ both numbers are fixed, so the same slow diagonal choice is possible for all the indicated targets. The weighted $\bar\partial$ argument is unchanged, with Dirichlet energy still invariant under the similarities and the log-square maps. For a fixed label of depth $n$, the normalized change over a unit disk at large radius $R$ is now $O(h^{-n}/R)$ instead of $O(b^n/R)$, and hence still tends to zero. On angular length $\gtrsim h^n$ the negative weight has magnitude $\gtrsim \gamma^n R^\rho$, giving the proximity mean $\gtrsim(h\gamma)^n R^\rho$ on every sufficiently large radius for that label. As in the companion, the upper characteristic bound is $O(R^\rho)$ and one nonidentical target gives the matching lower bound. This proves (3), and finishes the characterization (1).
