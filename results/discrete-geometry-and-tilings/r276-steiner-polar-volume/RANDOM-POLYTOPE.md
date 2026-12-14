# Best-direction polar-volume growth of a random symmetric polytope

> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/r276.md). This is an internal review of a proposed proof, not a formal verification or external peer review.

[Problems 3 and 4 of the 2010 AIM workshop on Mahler's conjecture and duality, p. 1](https://aimath.org/WWN/mahlerduality/mahlerduality.pdf#page=1) concern the increase of polar volume under one Steiner symmetrization. Here we give a different construction from the [polynomial-generator zonotope example](PROOF.md), with a larger lower bound and a matching upper bound **for the same random model**.

**Theorem.** Let $L=100\sqrt{n\log n}$ and $N=\lceil e^L\rceil$. For independent uniform $a_1,\ldots,a_N\in S^{n-1}$, set $K=\operatorname{conv}\{\pm a_i:1\le i\le N\}$. With probability tending to one,
$$
c(n\log n)^{1/4}\ \le\
\inf_{u\in S^{n-1}}
\frac{|(\operatorname{St}_u K)^\circ|}{|K^\circ|}
\ \le\ C(n\log n)^{1/4}
$$
for absolute $c,C>0$. The upper bound concerns this model only; we make no assertion that the order is optimal over all convex bodies.

Write $A=K^\circ=\{y:|a_i\cdot y|\le1\ \forall i\}$, $H_u=u^\perp$, $B_u=(\operatorname{St}_u K)^\circ$. Here $\operatorname{St}_u$ centers the chords parallel to $u$ on $H_u$. Two elementary facts will be useful:
$$
\begin{aligned}
& y\in H_u,\quad y\pm x\in A
  \quad\Longrightarrow\quad
  y+t u\in B_u\quad(|t|\le |x\cdot u|),\\
& |B_u|\le 2h_A(u)\,|A\cap H_u|.
\end{aligned}
\tag{1}
$$
For the first, pair the two endpoints of a chord $p+[m-r,m+r]u$ of $K$, $p\in H_u$, with $y+x,y-x$ in either order. Averaging the two polar inequalities gives $p\cdot y+r|x\cdot u|\le1$. For the second, the central chord of $K$ is unchanged, so $h_{B_u}(u)=h_A(u)$. The projection of $K$ to $H_u$ is unchanged, so $B_u\cap H_u=A\cap H_u$. Reflection symmetry places $B_u$ in the indicated cylinder.

## 1. Radial scales

Let $p(r)=\mathbb P(|a_1\cdot r e_1|>1)$, define $r_0$ by $Np(r_0)=1$, and put
$$
R=r_0\exp(20\log n/L).
$$
We record, for all large $n$,
$$
r_0\sim\sqrt{n/(2L)},\qquad
\frac L4\le \frac{d\log p(r)}{d\log r}\le16L
\quad(r_0/2\le r\le2r_0).
\tag{2}
$$
Indeed $p(r)$ for $r>1$ is a normalizing constant of order $\sqrt n$ times $\int_z^1(1-s^2)^{(n-3)/2}ds$, $z=1/r$. Integration by parts gives this integral as
$$
\frac{(1-z^2)^{(n-1)/2}}{(n-1)z}
\left(1+O\!\left(\frac1{nz^2}\right)\right)
$$
when $nz^2\to\infty$: the remainder is at most the integral itself divided by $(n-1)z^2$. For $r$ a fixed multiple of $\sqrt{n/(2L)}$, this gives $\log p(r)=-(1+o(1))n/(2r^2)$, proving the first assertion by monotonicity. Dividing the density at $z$ times $z$ by the integral gives the second.

With probability tending to one, $A\subset R B_2^n$. In fact put $R'=r_0\exp(16\log n/L)$. Then $Np(R')\ge n^4$ by (2). Take an $n^{-3}$-net of the unit sphere of size at most $(1+2n^3)^n$. For every net point $\theta$, except on an event of total probability at most $(1+2n^3)^n e^{-n^4}$, some $i$ has $|a_i\cdot\theta|>1/R'$. Since $1/R'-1/R>n^{-3}$ for large $n$, this proves the containment.

Write $\kappa_d=|B_2^d|$ and
$$
V_d=d\kappa_d\int_0^R r^{d-1}(1-p(r))^N\,dr
\qquad(d=n-1,n).
$$
These are the expected volumes of the intersections of the truncated $A$ with fixed $d$-subspaces. We have
$$
V_d\ge c\kappa_d r_0^d,\qquad
V_{n-1}/V_n\asymp\sqrt n/r_0\asymp\sqrt L.
\tag{3}
$$
The lower bound follows by integration to $r_0$. For the ratio use $\kappa_{n-1}/\kappa_n\asymp\sqrt n$ and compare the integrals on $[r_0/2,R]$ where $r\asymp r_0$; for each dimension the omitted part below $r_0/2$ is negligible by the lower bound.

## 2. A random displacement at a fixed point

Fix $u$ and define $G_u$ to be the $(n-1)$-volume of $y\in H_u$, $|y|\le R$, such that
$$
\exists x,\quad |x|\le b,\qquad x\cdot u\ge b/2,\qquad y+x,y-x\in A ,
\tag{4}
$$
where $b=10^{-8}$. This is a measurable volume since the witnesses range over a compact set and all constraints are closed. We prove
$$
\mathbb E G_u\ge (1-o(1))V_{n-1}.
\tag{5}
$$
It suffices to treat $y$ with $r=|y|\in[r_0/2,R]$ and $Np(r)\le n^{3/4}$. The smaller radii contribute negligibly by (3). The remaining excluded radii contribute at most $\kappa_{n-1}R^{n-1}e^{-n^{3/4}}=o(V_{n-1})$, since
$$
(R/r_0)^n=\exp(20n\log n/L)=\exp(L/500).
\tag{6}
$$

For such a fixed $y$ condition on $y\in A$. The $a_i$ remain independent, each uniform subject to $|a_i\cdot y|\le1$. Set
$$
s_i=1-|a_i\cdot y|,\qquad \delta=10b\sqrt{\log n/n}.
$$
By (2), for $0\le t\le2b$,
$$
\mathbb E[\#\{i:s_i\le t\}\mid y\in A]
\le\frac{Np(r/(1-t))}{1-p(r)}
\le 2 n^{3/4}\exp(32Lt).
\tag{7}
$$
In particular the number of active indices, those with $s_i\le\delta$, is at most $n^{9/10}$ with conditional probability $1-o(1)$, since $32L\delta<0.01\log n$.

Condition now on every scalar $a_i\cdot y$. The directions of their components transverse to $y$ are still independent and uniform in the unit sphere of $y^\perp$. Let $W$ be the span in $y^\perp$ of the transverse components for active indices. Put $v=u-\operatorname{proj}_W u$. When the count bound holds,
$$
\mathbb E[|\operatorname{proj}_W u|^2\mid (a_i\cdot y)_i]\le n^{9/10}/(n-1)
$$
by rotational invariance, since $u\perp y$. Thus with conditional probability $1-o(1)$ we have $v\cdot u\ge1/2$. Always $|v|\le1$, and $v$ is perpendicular to every active $a_i$.

For an inactive index, conditional also on the active transverse components, $a_i\cdot v$ has the law of a sphere coordinate in dimension $n-1$ times a factor at most one. For $s_i>b$ we automatically have $b|a_i\cdot v|\le s_i$. In the band $2^j\delta<s_i\le 2^{j+1}\delta$, $j\ge0$, with $2^j\delta\le b$, the probability of failure is at most
$$
2\exp(-n\,4^j\delta^2/(4b^2)).
$$
Here a uniform sphere coordinate in dimension $n-1$ has two-sided tail at most $2\exp(-nz^2/4)$ for large $n$, for instance by the Gaussian representation and the normal tail bound conditional on the other squared coordinates. Taking expectations of the union bound and using (7), the total conditional failure probability given $y\in A$ is at most
$$
4 n^{3/4}\sum_{j\ge0}
\exp\!\left(64L\,2^j\delta-25\cdot4^j\log n\right)=o(1).
$$
Therefore $x=bv$ gives (4) with probability $1-o(1)$ conditional on $y\in A$, uniformly in the stated radial range. Indeed $|a_i\cdot y|+b|a_i\cdot v|\le1$ for every $i$. Integration proves (5).

## 3. Simultaneous lower bounds and a matching direction

Consider the three types of random volumes
$$
|A\cap R B_2^n|,\qquad |A\cap H_u\cap R B_2^n|,\qquad G_u .
$$
For each let $d$ be the dimension in which it is measured. Altering one $a_i$ can change membership of a point $y$ only when $|a\cdot y|\ge1-b$ for either the old or the new normal $a$. This also holds for the existential condition in (4), since outside these caps the changed constraint is automatic for **all** permitted witnesses. The absolute change in volume is at most
$$
4\kappa_d R^d\exp\left(-\frac{(d-1)(1-b)^2}{2R^2}\right)
\le V_d e^{-0.9L}
\tag{8}
$$
for all large $n$. Indeed the uniform measure of a cap pair in a ball is at most that for its boundary sphere; the projection of $a$ into the subspace has norm at most one. For a sphere in dimension $d$ the two-sided coordinate tail at $z$ is at most $2(1-z^2)^{(d-1)/2}$ by conditioning a standard Gaussian direction on the other squared coordinates. Now use (2), (3), (6).

By the bounded differences inequality, a deviation larger than $V_d/4$ from the expectation has probability at most
$$
2\exp\!\left(-\frac{e^{1.8L}}{8N}\right)
$$
for each volume. Apply this to a fixed $n^{-3}$-net of directions as in Section 1. The union bound still tends to zero. Consequently, with probability tending to one we have $A\subset R B_2^n$, $|A|\asymp V_n$, and, for every net direction $u$,
$$
G_u\ge V_{n-1}/2,\qquad |A\cap H_u|\le2V_{n-1}.
\tag{9}
$$

For any unit $w$, rotate a closest net direction $u$ to $w$ by an orthogonal $Q$ with $\|Q-I\|\le n^{-3}$. Set $D=1+n^{-3}(R+b)$; then $D^n=1+o(1)$. For every $y$ and witness $x$ counted in $G_u$, we have $Q(y\pm x)/D\in A$ by the defining slab inequalities. Thus (1) gives vertical segments in $B_w$ of height at least $b/D$ above a set of $(n-1)$-volume at least $G_u/D^{n-1}$. This proves $|B_w|\ge c V_{n-1}$ for every direction. Rotating in the reverse direction and dividing by $D$ also maps $A\cap H_w$ into $A\cap H_u$, so $|A\cap H_w|\le C V_{n-1}$.

Finally take $w=a_1$. Its defining slab implies $h_A(w)\le1$, so (1) gives $|B_w|\le C V_{n-1}$. Dividing both bounds by $|A|\asymp V_n$ and using (3) proves the stated matching estimates for the same body.
