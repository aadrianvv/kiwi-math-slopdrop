# A purely atomic singular inner function in the uniform closure of the continuous ones

> **Verification campaign (2026-12):** VERIFIED (internal proof review, not peer review or formal verification) — [report](../../../review/reports/r264.md)

[Hayman–Lingham, *Research Problems in Function Theory*, Problem 8.19](https://arxiv.org/pdf/1809.07200#page=195) attributes to K. Stephenson the question whether each discrete singular inner function has positive $H^\infty$ distance from the continuous singular inner functions. Here “continuous” refers to the absence of atoms of the singular measure, not to continuous boundary values. The problem list credits the **reverse** counterexample to [Stephenson, *Omitted values of singular inner functions*](https://doi.org/10.1307/mmj/1029002008). We take that bibliographic distinction from the problem list; a direct full-text comparison with the latter article has not been made.

For a finite positive singular measure $\mu$ on the circle put
$$
 S_\mu(z)=\exp\int\frac{z+e^{is}}{z-e^{is}}\,d\mu(s).
$$

**Theorem.** For every nonzero finite sum of positive point masses $\mu_0$ and every $\epsilon>0$, there is a positive purely atomic measure $\mu\ge\mu_0$, with $(\mu-\mu_0)(\mathbb T)<\epsilon$, and a sequence of positive atomless singular measures $\nu_i$ of mass $\mu(\mathbb T)$ such that
$$
 \|S_\mu-S_{\nu_i}\|_{H^\infty}\le 2^{-i},\qquad i\ge1.
$$
In particular the answer to Problem 8.19 is **no**, even starting with a prescribed atom of mass greater than one. In contrast, if $\mu$ has an isolated atom, the distance from every atomless singular inner function is at least one (§4). Thus both behaviors occur densely among positive purely atomic measures in total variation.

## 1. Boundary phases

Use ordinary angular length $|E|$ for measurable subsets of the circle. At every finite construction step all measures are supported on compact null sets. Off those sets we can use the smooth real phase
$$
 P_\sigma(x)=\int\cot\frac{x-s}2\,d\sigma(s)
$$
for a signed difference of measures. Indeed the boundary difference $|S_\mu-S_\nu|$ there is $|1-e^{-iP_{\mu-\nu}(x)}|$. For $0<\tau<1$ let
$$
 b(\mu,\nu;\tau)=|\{x:|S_\mu(e^{ix})-S_\nu(e^{ix})|>\tau\}|.
$$
Changing the definition on the exceptional null sets has no effect.

Two facts will be used.

* Given a finite positive sum of point masses $\alpha$ and any $\eta,\zeta>0$, one can choose a positive atomless measure $\beta$ on a compact null set with the same mass, such that $|P_{\alpha-\beta}|\le\eta$ except on a set of length $<\zeta$. Indeed take tiny open arcs about the finitely many atoms with total length $<\zeta$. Replace each atom by a scaled Cantor probability of the same mass on a sufficiently small subarc about it. Uniform continuity of the kernel away from the diagonal gives the bound on the complement. For $\alpha=0$ take $\beta=0$.
* Consequently if $\alpha$ is to be added to $\mu$, any **inactive** comparison $\nu$ can be updated by adding such a $\beta$ to give
$$
 b(\mu+\alpha,\nu+\beta;\tau+\eta)\le b(\mu,\nu;\tau)+\zeta . \tag{1}
$$
This uses $|e^{iu}-e^{iv}|\le |u-v|$ and the triangle inequality.

## 2. An active correction

Suppose $0<\delta\le1/2$, $\delta/2\le\tau<\delta$, $\eta,\zeta>0$, $\tau+\eta\le\delta$. At a finite step let $\mu$ be a finite sum of point masses and $\nu$ atomless singular on a compact null set. Write $b=b(\mu,\nu;\tau)$. There are additions $\alpha$ a finite positive sum of point masses and $\beta$ positive atomless on a compact null set, with equal mass at most $b$, such that
$$
 b(\mu+\alpha,\nu+\beta;\tau+\eta)
 \le (1-c_\delta)b+\zeta,\qquad c_\delta=\delta/250000. \tag{2}
$$

For $b=0$ take zero additions. Otherwise work off the old compact null supports. The bad set $E$ there is open. Choose a finite union $J$ of closed arcs compactly contained in $E$, with total length at least $3b/4$. The old phase $P=P_{\mu-\nu}$ has bounded derivative on $J$. Divide the circle into equal cells of length $\ell=2\pi/M$, taking $M$ sufficiently large. Use just the cells contained in $J$, so they have total length at least $b/2$ for large $M$.

In each used cell with center $p$, place an atom of mass $\ell$ at $p$ for $\alpha$, and for $\beta$ place an atomless Cantor measure of mass $\ell$ supported on a compact null subset of $[p+\ell/4,p+3\ell/8]$. The masses match cell by cell. At points outside $E$, distance to $J$ is bounded below, so a pair in one cell changes the phase by at most $C_J\ell^2$ by the mean value theorem in the source variable. The total change outside $E$ is therefore $\le\eta$ for $M$ large. Thus previously good points stay good at threshold $\tau+\eta$, up to a null set.

We give uniform constants for the new good portion inside a used cell. On
$$
 p+\ell/100\le x\le p+2\ell/100
$$
the derivative of the local atom's phase is $-(\ell/2)\csc^2((x-p)/2)$, of absolute value between $5000/\ell$ and $5000\pi^2/\ell$. The other derivatives have combined absolute value at most $301/\ell$. Indeed:

* The old derivative is at most $1/\ell$ after refining.
* At circular distance $d\le\pi$ the kernel derivative is at most $\pi^2/(2d^2)$ in absolute value. The local Cantor measure is at distance at least $\ell/5$. In a cell $k$ steps away, counted by shortest circular grid distance, both measures are at distance at least $k\ell/2$, and at most two cells occur for each $k\ge1$. Their total derivative bound, including the local Cantor measure, is at most
$$
 \frac{\pi^2}{2\ell}\left(25+16\sum_{k\ge1}k^{-2}\right)<300/\ell .
$$

The full new phase is thus strictly decreasing with absolute derivative between $4000/\ell$ and $51000/\ell$. Its image has length at least $40$, hence contains a whole interval of length $\delta$ centered at a multiple of $2\pi$. The inverse image has length at least $\delta\ell/51000$ and on it the boundary difference is at most $\delta/2$. This estimate does not depend on the old phase or on the cell. Summing over the used cells gives a gain at least $\delta b/102000$, proving (2), even without its additive allowance.

## 3. Simultaneous approximation and passage to the limit

Start with $\mu_0$. Introduce comparison indices $1,2,\ldots$ successively and visit each infinitely often, one active index at each step, for example in the order
$$
 1;\quad 1,2;\quad 1,2,3;\quad\ldots
$$
Let $\delta_i=2^{-i}$ and $c_i=c_{\delta_i}$. At its introduction just before its first active step, index $i$ starts at threshold $\delta_i/2$. Apply the first fact of §1 to the current finite atomic measure to initialize $\nu_i$ with matching mass and bad length
$$
 b_{i,0}\le\epsilon c_i 2^{-i-3}.
$$
All comparisons already introduced are updated at every step. Number these updates separately for each index, from $n=1$. At its $n$th update increase its threshold by $\eta_{i,n}=\delta_i2^{-n-1}$, so the thresholds stay below $\delta_i$. Use leakage allowance
$$
 \zeta_{i,n}=\epsilon c_i2^{-i-n-3}.
$$

At each step the active index determines the common atomic addition $\alpha$ by §2 and takes its matching $\beta$. Every other introduced comparison uses §1 with this **same** $\alpha$ and its own tolerances to add its own atomless measure. Each finite step thus preserves the required types of measures and equality of their masses. Writing $b_{i,n}$ for the bad length after the update, (1)–(2) say
$$
 b_{i,n}\le b_{i,n-1}+\zeta_{i,n}
 -\mathbf 1_{\{i\text{ active at this update}\}}c_i b_{i,n-1}.
$$
Summation yields
$$
 \sum_{n:\,i\text{ active}} b_{i,n-1}
 \le \frac{b_{i,0}+\sum_{n\ge1}\zeta_{i,n}}{c_i}
 \le\epsilon\,2^{-i-2}.
$$
The cost of each atomic addition is at most the corresponding active $b_{i,n-1}$. Summing over $i$ gives total cost $<\epsilon$. Also $b_{i,n}\to0$ for each $i$: it tends to zero just before active visits by the sum bound, and any subsequent increase is bounded by the remaining summable leakage.

The increasing atomic measures converge in total variation to a purely atomic $\mu$. For each $i$ the increasing comparisons converge in total variation to an atomless singular $\nu_i$ of the same mass as $\mu$. Indeed each is a countable sum of finite atomless measures carried by compact null sets, so it has no atoms and is carried by a null union.

To pass the boundary estimates to the limit, recall that $S_\sigma$ is inner for positive singular $\sigma$. For positive singular increments $\gamma$ we have, in $H^2$ with normalized circle measure,
$$
 \|S_{\sigma+\gamma}-S_\sigma\|_2^2
 =\|S_\gamma-1\|_2^2
 =2(1-e^{-\gamma(\mathbb T)}).
$$
Thus for each fixed comparison both inner functions converge in boundary $L^2$, hence in measure. The bad lengths tending to zero with thresholds at most $\delta_i$ force $|S_\mu-S_{\nu_i}|\le\delta_i$ almost everywhere. The $H^\infty$ norm is the boundary essential supremum. This proves the full uniform approximation, rather than just compact convergence.

## 4. Contrast: an isolated atom

This contrast is not new. [Herrero, p. 167](https://msp.org/pjm/1974/51-1/pjm-v51-n1-p16-p.pdf#page=2) records the stronger distance two for unequal boundary spectra. An atomless measure cannot have an isolated support point, so that criterion applies here. We include a direct proof of the weaker bound used above.

Suppose $\mu$ has an atom of mass $a>0$ at $1$ after rotation, and the rest of its support is bounded away from $1$. Use $w=(1+z)/(1-z)$ in the right half-plane. Then
$$
 S_\mu(z(w))=\exp(-aw-B(w))
$$
where $B$ tends to a purely imaginary constant as $|w|\to\infty$. If $\nu$ is atomless, write $S_\nu(z(w))=\exp(-G(w))$ via its defining integral, so $\Re G\ge0$ and $G(x)/x\to0$ as $x\to+\infty$ on the real axis. The latter follows by dominated convergence: the disk Herglotz kernel at $z(x)$, divided by $x$, has modulus at most one for $x\ge1$ and tends to zero off the point $1$.

If the distance were less than one, choose $t>0$ so small that $e^{-2at}$ is strictly larger than that distance. On both vertical lines $\Re w=t,2t$, for $|\Im w|$ large the quotient $S_\nu/S_\mu$ then lies in a fixed closed disk centered at $1$ of radius less than one. Taking a continuous logarithm on each upper or lower tail, the possible integer multiple of $2\pi i$ is constant on that tail. Hence
$$
 G(x+iy)=iay+O(1)\quad(|y|\to\infty,\ x=t,2t).
$$
In particular $\Re G$ is bounded on the line $\Re w=t$. It is also bounded to its right: the positive harmonic representation in that half-plane is a Poisson integral of its bounded continuous boundary data plus a nonnegative multiple of $\Re w-t$. Indeed $G$ extends analytically across every finite point of the line, excluding a singular boundary part there, and $G(x)/x\to0$ kills the linear term.

The interior gradient estimate for $\Re G$ now gives $|G'(w)|\le C/(\Re w-t)$. Integrate from $2t$ horizontally to $2t+|y|$, then vertically by $iy$, then horizontally back to $2t+iy$. This gives $G(2t+iy)=O(\log(2+|y|))$, contradicting the linear imaginary growth. Thus the asserted distance is at least one.

Finite nonzero atomic sums are dense among nonzero positive purely atomic measures in total variation. The contrast just proved, together with the theorem starting from any such finite sum, gives the two density statements.
