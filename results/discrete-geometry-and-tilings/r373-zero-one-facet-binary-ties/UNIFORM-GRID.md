# A uniform lower bound for facets on integer grids

> **Research draft.** Not independently reviewed. No claim of priority or formal verification.

For integers $d\ge2$, $K\ge1$, let $G_d(K)$ be the largest number of facets of a full-dimensional polytope with vertices in $\{0,\ldots,K\}^d$. Put $\nu_d=d(d-1)/(d+1)$.

**Theorem.** With absolute constants, uniformly in the integer $K\ge1$ and all sufficiently large $d$,
$$
 \boxed{\qquad
 d!\,K^{\nu_d}\exp(-O(\log^2 d))\ \le\ G_d(K)\ \le\ O((d-2)!\,K^{\nu_d}).
 \qquad}
$$
The upper bound is [Fleiner, Kaibel and Rote, Theorem 7(a)][FKR]. For fixed $d$, [Bárány and Larman, Theorem 1][BL] already give the lower exponent $\nu_d$ from the integer hull of a ball. The point here is joint uniformity, including the leading factorial in $d$. For $K=1$ this particular error term already follows from [Castillo and Ferroni][CF], whose Hamming-layer construction motivates §1. The separate binary tie construction improves the error for that alphabet. No result from the latter proof is needed here.

For bounded or moderately growing $K$, lift a staircase triangulation of a grid using base-$K$ controls. Simply increasing the alphabet indefinitely would lose a power of $K$ from the integer number of controls. For larger $K$, instead divide a paraboloid into nearly tangent patches. On many patches the plane supporting the grid has a well-conditioned lattice and a useful denominator. We can afford a constant number of local controls there. Coning from the next parallel lattice plane gives facets with small enough tilts to survive taking a single convex hull.

## 1. Staircases with auxiliary coordinates

We use the following construction with $m\le d$ ordinary coordinates and $c=12D$ auxiliary coordinates, grouped in $D$ levels of twelve. Let $A\ge2$ be an integer base. Digits are in $[0,A]\cap\mathbb Z$, except that for $A=2$ one may use binary digits only. Give each coordinate on level $i$ weight $A^i$, $0\le i<D$, obtaining a vector $b\in\mathbb Z^c$.

Suppose $m\ge c-1$, and let $\mathcal Z$ be a finite set of points in $\mathbb Z^m$ of sup norm at most $M$, such that
$$
 A^D\ge d^5(M+1)^2 .
 \tag{1}
$$
Suppose $\mathcal Z$ contains all corners of $J\ge1$ distinct integer unit cubes. We construct a polytope $Q$ in dimension $m+c$ whose generating points have ordinary part $z\in\mathcal Z$ and auxiliary part in the digit range, with at least $Jm!$ facets.

Define, with $\binom y2=y(y-1)/2$ also for negative integers,
$$
 f(z)=\binom{\sum_i z_i}{2}-5m\sum_i\binom{z_i}2.
$$
For every cube $u+[0,1]^m$ and each ordering, relabel the coordinates in this order and put
$$
 l_i=\sum_j u_j-5m u_i+i-1 .
$$
Then on the entire integer lattice,
$$
 f(z)\le f(u)+l\cdot(z-u)
 \tag{2}
$$
with equality exactly at the $m+1$ successive vertices of the staircase from $u$ adding unit vectors in the given order. In fact, writing $y=z-u$, the difference of the left side and the right side is
$$
 \sum_{i<j}(y_i-1)y_j-(5m-1)\sum_i\binom{y_i}2 .
$$
For integers $a,b$ one has $(a-1)b\le 2(\binom a2+\binom b2)$. If the product is positive, either $a\ge2,b\ge1$ or replace $(a,b)$ by $(1-b,1-a)$ to reduce to that case. Then the desired bound follows directly from $a(a-1)+b(b-1)-(a-1)b=(a-b)^2+a(b-1)\ge0$. Thus outside the binary cube the displayed difference is strictly negative. Within that cube equality requires exactly an initial string of ones.

The space $b^\perp$ has a basis of $c-1$ integer transfers: adjacent swaps $e_{i,j}-e_{i,j+1}$ within levels and one carry $A e_{i,1}-e_{i+1,1}$ between consecutive levels. For binary digits use instead $e_{i,1}+e_{i,2}-e_{i+1,1}$. Their common orthogonal complement is precisely $\mathbb R b$. Assign to each $z$ one transfer $v$ by the residue of $\sum_i z_i$ modulo $c-1$, using all transfers bijectively. Take two auxiliary options $\xi^-,\xi^+$ satisfying
$$
 \xi^+-\xi^-=v,\qquad b\cdot \xi^-=b\cdot \xi^+=4A^D+f(z).
$$
Indeed begin with the negative and positive parts of $v$, respectively. Their common cost is at most $A^D$. The target is between $3A^D$ and $5A^D$ by (1) for large $d$. At least ten unused coordinates on every level allow common additions of every value from zero to $10(A^D-1)$ by ten disjoint copies of base-$A$ notation. All entries belong to the permitted digit range.

Let $Q$ be the convex hull of all the resulting pairs $(z,\xi^\pm)$. The functional and maximum associated to (2) are
$$
 \phi(z,\xi)=b\cdot\xi-l\cdot z,\qquad h=4A^D+f(u)-l\cdot u .
$$
The tight points project to a staircase and give all $c-1$ transfer directions, since the successive sums are consecutive. Their affine span has dimension $m+c-1$. Another cube corner is strictly below the maximum for $m\ge2$ as used here. Thus $Q$ has full dimension, and the counted facets are distinct because the projected tight sets recover the cube and ordering.

We record estimates for the use in §4. When $m+c\le d$, $d$ is sufficiently large and $A\ge100$, all these supports satisfy
$$
 3 A^D\le h\le5 A^D,\qquad
 \|\phi\|_1\le A^D,\qquad
 h-\phi(z_*)\ge 2 A^D\quad(\|z_*\|_\infty\le1).
 \tag{3}
$$
Here and below $z_*$ in a functional of $m+c$ variables denotes all its coordinates. Indeed $\|l\|_1=O(d^2(M+1))$, $|f(u)|+|l\cdot u|=O(d^2(M+1)^2)$, and $\|b\|_1=12(A^D-1)/(A-1)$.

## 2. A lattice chart estimate

Let $s=d-1$. There is a fixed
$$
 T=\exp(C_1(\log d)^2)\ge d^{100}
$$
such that for any lattice $\Lambda\subset\mathbb R^s$ with Euclidean minima
$$
 \lambda_1(\Lambda)\ge t/d^6,\qquad
 \lambda_1(\Lambda^*)\ge 1/(t d^6),
 \tag{4}
$$
one can choose a basis matrix $B$ with
$$
 \|B\|_{\infty\to\infty}\le Tt,\qquad
 \|B^{-1}\|_{\infty\to\infty}\le T/t .
 \tag{5}
$$
This is a standard consequence of Seysen reduction; see also [Bennett, Dadush and Stephens-Davidowitz][BDS]. We recall an argument to keep track of uniformity.

Choose successively a shortest vector in the orthogonal projection of the lattice beyond the preceding span and lift it. A shortest vector is primitive in the projected lattice, so each selection extends a primitive partial basis. Write $g_i$ for its projected length. For a consecutive block $j,\ldots,i$ of length $h$, its projected sublattice has determinant $\prod_{l=j}^i g_l$ and first minimum at least $g_j$. Minkowski's convex body theorem on a cube implies
$$
 g_j\le\sqrt h\,\left(\prod_{l=j}^i g_l\right)^{1/h}.
$$
Fix $i$ and put $a_j=\log(g_j/g_i)$ for $j\le i$. For $h=i-j+1\ge2$, the inequality gives $a_j\le(\sum_{l=j+1}^i a_l)/(h-1)+h\log h/(2(h-1))$. The average on a growing block ending at $i$ therefore increases by at most $\log h/(2(h-1))$ at each step. Since $a_i=0$, this yields $\log(g_1/g_i)=O(\log^2 d)$ as an upper bound. Thus $g_i\ge t\exp(-O(\log^2 d))$. For the upper bound use the full projected suffix from $i$ of rank $h=s-i+1$. Its dual is the intersection of $\Lambda^*$ with the projected subspace. Hence by (4) and Minkowski the suffix determinant is at most $(\sqrt h\,t d^6)^h$, giving $g_i\le h t d^6$.

The triangular factorization of the basis now has the form $O\operatorname{diag}(g_i)U$ with $O$ orthogonal and $U$ upper unitriangular. By integral upper unitriangular column operations, both $U$ and its inverse can be made of operator norm $\exp(O(\log^2 d))$. Indeed recursively reduce the two diagonal blocks of nearly equal sizes. If the resulting blocks are $P,Q$ and the upper-right block is $C$, right multiplication by an integral block shear makes all entries of $X=P^{-1}C+Z$ at most $1/2$ in absolute value, by rounding with an integral $Z$. The new matrix factors as $\operatorname{diag}(P,Q)$ times a block shear with off-diagonal block $X$. The shear and its inverse have Euclidean operator norms at most $1+d$, and the recursion has $O(\log d)$ levels. Combining the estimates and changing to sup norms proves (5) with a sufficiently large fixed $C_1$.

## 3. Moderate grids and large-grid scales

If $K\le T^{1000}$, take $A=\max(2,K)$ and
$$
 D=\lceil\log_A(d^5(K+1)^2)\rceil,\quad c=12D,\quad m=d-c .
$$
We have $c=O(1+\log d/\log(K+1))$, so $m\ge c-1$ for large $d$. Apply §1 to $\mathcal Z=\{0,\ldots,K\}^m$ with binary digits when $K=1$. This gives
$$
 m!\, K^m\ge d!\,K^{\nu_d}(dK)^{-c}
 \ge d!\,K^{\nu_d}\exp[-O(\log^2 d)] .
$$
Here $c\log(dK)=O(\log^2 d+\log K)$. This settles all moderate grids.

For the rest assume $K>T^{1000}$ and set
$$
 t=K^{1/(d+1)},\qquad Q_0=t^s=K/t^2,\qquad
 R=T^{100},\qquad H=Rt.
$$
In particular $Q_0>T^{900}$ and $K/H$ grows faster than any fixed polynomial in $d$. Tile a subcube of $[0,K]^s$ by $N^s$ axis-aligned cubes of side $H$, where $N=\lfloor K/H\rfloor$, using the ordinary aligned grid starting at zero. We will retain at least half their centers $x_i$. The reference height is
$$
 F(x)=K/2+\alpha\cdot x-\frac{\|x\|_2^2}{100s K},
 \qquad \alpha\in[-1/(20s),1/(20s)]^s .
$$
Thus $F$ takes values in $[0.4K,0.6K]$. Write $\tau_i$ for its tangent affine function at $x_i$.

**Simultaneous approximation claim.** Some choice of $\alpha$ makes at least half of the centers admit integers $p\in\mathbb Z^s,q\in\mathbb Z$ (depending on the center) with
$$
 Q_0/d^4\le q\le Q_0,\qquad
 \gcd(p_1,\ldots,p_s,q)=1,\qquad
 \|q\nabla F(x_i)-p\|_\infty\le 8/t,
 \tag{6}
$$
for which $\Lambda=\{x\in\mathbb Z^s:p\cdot x\equiv0\pmod q\}$ obeys (4). This lattice has determinant $q$.

**Proof of the claim.** Choose $\alpha$ uniformly from its box. At a given center $g=\nabla F(x_i)$ is uniform in a translated box of side $h_0=1/(10s)$. Put $L=\lfloor Q_0\rfloor$. For each $1\le q\le L$ let $p$ be the nearest integral vector to $qg$ by coordinate, resolving ties arbitrarily. Give this approximation weight 1 if $t\le16$. If $t>16$, use
$$
 W_q=\prod_{j=1}^s\left(1-\frac{\|qg_j\|_{\mathbb T}}{\rho}\right)_+,\qquad
 \rho=4/t,
$$
where the torus norm is distance to the nearest integer; denote the constant weights by $W_q$ as well. Positive weight implies the accuracy in (6). Write $\mu=1$ or $\rho^s$, respectively.

For **every** $g$ the total weight is at least $Q_0\mu/3$ for large $d$. In the nonconstant case the tent product $W(x)$ on the torus has nonnegative, absolutely summable Fourier coefficients and mean $\mu$, since each factor is the autocorrelation of an interval indicator divided by $\rho$. Hence
$$
 \sum_{a,b=0}^L W((a-b)g)\ \ge\ (L+1)^2\mu .
$$
The left side is at most $(L+1)(1+2\sum_{q=1}^L W_q)$. This gives the assertion, since $Q_0\mu=4^s$ in that case. In the constant case the assertion is immediate.

For a given $q$, possible $p$'s lie in a box with at most $qh_0+2$ integer values per coordinate. Each fixed $p$ accounts for expected weight at most $\mu/(qh_0)^s$, by integrating over its rounding cell. Thus for $q\ge d^4$ the total expected weight per $q$ is at most $2\mu$ for large $d$. The expected weight of $q<Q_0/d^4$ is at most
$$
 d^4+2 Q_0\mu/d^4=o(Q_0\mu)
$$
by the preceding estimates and $Q_0>T^{900}$.

It remains to exclude unsuitable numerators on the large denominators. Below, use the possible integer box for $p$, normalizing counts by $(qh_0)^s$, so that the normalized count times $\mu$ bounds expected weight. Write $w=qh_0$. For a divisor $l\ge2$ of $q$, the normalized count with $l\mid p_j$ for all $j$ is at most $(1/l+2/w)^s$. The sum over $2\le l\le q$ is $o(1)$ uniformly: up to $\sqrt w$ use $(1+2/\sqrt w)^s\sum_{l\ge2}l^{-s}$, and above use $q(3/\sqrt w)^s$. This handles nonprimitive numerators.

For primitive numerators, $\Lambda^*=\mathbb Z^s+(p/q)\mathbb Z$, by inclusion and index. A violation of the dual bound in (4) requires
$$
 \|(a/q)p\|_{\mathbb T,\infty}<1/(td^6)
 \quad\text{for some }1\le a<q,
$$
where the norm is maximum coordinate distance to an integer. Write $l=q/\gcd(a,q)$. When $l\le td^6$ this forces all $p_j$ divisible by $l$, impossible. For $l>td^6$ the fraction of residues $p_j$ modulo $q$ satisfying the displayed inequality is at most $3/(td^6)$. The possible box fits injectively modulo $q$ in every coordinate. Counting all residue classes and dividing by $w^s$ bounds the total normalized count over these $a$ by
$$
 q\left(\frac{30s}{td^6}\right)^s=o(1)
$$
since $q\le t^s$.

For the primal bound it suffices to exclude each nonzero $z\in\mathbb Z^s$ of sup norm $<t/d^6$ satisfying $p\cdot z\equiv0\bmod q$. The fraction of residue vectors $p$ doing so is $\gcd(z_1,\ldots,z_s,q)/q$. Bound the gcd by the sum of all positive common divisors of the coordinates of $z$. Counting nonzero such $z$ divisible by $l$ gives at most $(3t/(d^6l))^s$ for $l\le t/d^6$, and zero above. Consequently the normalized count is at most
$$
 \frac{(10s)^s}{q}\left(\frac{3t}{d^6}\right)^s
 \sum_{l\ge1}l^{1-s}=o(1),
$$
using $q\ge Q_0/d^4$.

The expected weight of unusable approximations is therefore $o(Q_0\mu)$, uniformly in the center. The deterministic total weight bound implies that the probability of no usable approximation is $o(1)$. Averaging over centers proves the claim; no independence between centers is needed. $\square$

## 4. Polytopes on the tangent patches

Keep centers from (6). At a given such center choose an affine function
$$
 \ell_i(x)=(p\cdot x+a_i)/q,\qquad a_i\in\mathbb Z,
 \qquad |\ell_i(x_i)-F(x_i)|\le1/(2q)
$$
by rounding the intercept. The integer points on its graph project onto a coset of $\Lambda$, and the same is true for the graph of $\ell_i+1/q$; both congruences are solvable by primitivity. Use the basis $B$ of §2 for $\Lambda$.

The core of the patch is the concentric cube of side $H(1-4/d^2)$. At least $H^s/(2q)$ points of the first coset lie there for large $d$: the translates of $B[-1/2,1/2)^s$ centered on these points cover the concentric cube of side $H(1-4/d^2)-Tt$ up to boundaries, so compare volumes using (5). The ratio of the latter volume to $H^s$ tends to one. In $B$-coordinates relative to any fixed coset representative, the range of each coordinate on the core has length at most $TR$ by (5).

Use
$$
 D=20,\qquad c=12D,\qquad m=s-c,\qquad A=\lfloor T^{20}\rfloor .
$$
Some fixed values of the last $c$ integer coordinates occur on at least
$$
 J_i\ \ge\ \frac{H^s}{2q(2TR)^c}
 \tag{7}
$$
core points. Indeed there are at most $(2TR)^c$ possibilities for large $d$. Choose one of these points as $x_b$. The selected core points have the form $x_b+B(u,0)$ with $u\in\mathbb Z^m$, $\|u\|_\infty\le TR$. Take their $u$'s as the origins of unit cubes in the ordinary coordinates. The set $\mathcal Z$ of all corners of these cubes obeys (1) with $M=TR+1$, since $A^D$ is of order $T^{400}$ and $R=T^{100}$. Apply §1 to these origins and write $Q_i$ for the resulting full-dimensional polytope in $\mathbb R^s$.

Embed $Q_i$ in the graph of $\ell_i$ via
$$
 z\ \longmapsto\ (x_b+Bz,\ \ell_i(x_b+Bz)).
$$
Every generating point is integral. Its projection is within $Tt(A+1)$ in sup norm of one of the selected core points, by (5). In particular all projections lie in the smaller-than-full patch of radius
$$
 H/2-H/d^2
 \tag{8}
$$
about $x_i$ in sup norm. Choose an integer point on the graph of $\ell_i+1/q$ whose projection $x_*$ satisfies $\|B^{-1}(x_*-x_b)\|_\infty\le 1/2$; it exists by translating the second coset by lattice vectors. This point, the apex, also satisfies (8). These points lie in $[0,K]^d$: the horizontal coordinates lie in the prescribed cubes, and the heights on either graph are in $[0,K]$ since $F(x_i)\in[0.4K,0.6K]$, $\|\nabla F(x_i)\|_1\le1/10$, $H=o(K)$ and (6) controls the slope error.

Take the pyramid over this embedded base with the indicated apex. A counted base facet $\phi(z)=h$ from §1 gives a lateral facet whose plane is the graph
$$
 L_i(x)=\ell_i(x)+
 \frac{h-\phi(B^{-1}(x-x_b))}
 {q\,[h-\phi(B^{-1}(x_*-x_b))]}.
 \tag{9}
$$
The denominator is positive by (3); the whole pyramid lies below or on the graph. Indeed the second term is nonnegative on the base, vanishes precisely on the counted facet, and is $1/q$ at the apex. There are at least $m!J_i$ distinct such facets on this pyramid.

## 5. All lateral facets survive together

We show that every plane (9) strictly dominates every generating point from the other patches. All estimates are in the original coordinates. By (5), (6), (3), and the value of (9) at the apex, for all $x$,
$$
 |L_i(x)-\tau_i(x)|\le
 \frac{2}{q}+
 \frac{8s}{qt}\|x-x_i\|_\infty+
 \frac{T}{qt}\left(\|x-x_i\|_\infty+H\right).
 \tag{10}
$$
In fact the extra slope in (9) has $\ell_1$ norm at most $T/(qt)$, by the ratio of (3) and the sup operator norm for $B^{-1}$. On the patch itself, any generating point $(x,y)$ has
$$
 |y-\tau_i(x)|\le 2/q+8s H/(qt),
 \tag{11}
$$
directly from its graph and (6).

Now take a point $(x,y)$ generated on another patch with center $x_j$, and let $l=\|x_i-x_j\|_\infty/H$, a positive integer. We have
$$
 \tau_i(x)-\tau_j(x)
 =\frac{\|x-x_i\|_2^2-\|x-x_j\|_2^2}{100s K}
 \ge \frac{2l^2 H^2}{100s d^2 K}.
 \tag{12}
$$
To see the last inequality, for a coordinate where the centers differ by $aH$ in absolute value, (8) bounds its contribution to the numerator below by $(a^2-a+2a/d^2)H^2\ge 2a^2 H^2/d^2$, since $a$ is a nonnegative integer. At least one has $a=l$.

The lower bound in (12) is at least $l^2 R^2/(50 d^3 Q_0)$. On the other hand the total of the error bounds (10) for $i$ and (11) for $j$ is $O(d^5 T R(l+2)/Q_0)$ by (6) and $\|x-x_i\|_\infty\le(l+1)H$. Since $R=T^{100}$ and $T\ge d^{100}$, the latter is strictly smaller for large $d$, uniformly in $K$ and $l$. Hence $L_i(x)>y$, as required. In particular every counted facet remains a facet of the convex hull of all the pyramids, with different patches giving distinct facets. The hull is full-dimensional because even one pyramid is.

Using (7), $q\le Q_0$ and $N^s\ge(K/H)^s/2$, we obtain at least
$$
 \frac{N^s}{2}\,m!\frac{H^s}{2Q_0(2TR)^c}
 \ \ge\ \frac{m!\,K^s}{8Q_0(2TR)^c}
$$
facets. Since $K^s/Q_0=K^{\nu_d}$, $m=d-1-c$ with $c=240$ constant, and $\log(TR)=O(\log^2 d)$, this gives the theorem. $\square$

## Sources

- [T. Fleiner, V. Kaibel and G. Rote, *Upper bounds on the maximal number of facets of 0/1-polytopes*][FKR], European Journal of Combinatorics 21 (2000), 121–130, [author PDF, Theorem 7](https://page.mi.fu-berlin.de/rote/Papers/pdf/Upper%2Bbounds%2Bon%2Bthe%2Bmaximal%2Bnumber%2Bof%2Bfacets%2Bof%2B0-1-polytopes.pdf#page=6).
- [I. Bárány and D. G. Larman, *The convex hull of the integer points in a large ball*][BL], Mathematische Annalen 312 (1998), 167–181.
- [F. Castillo and L. Ferroni, *Almost factorial many facets for 0/1-polytopes*][CF], 2026.
- [H. Bennett, D. Dadush and N. Stephens-Davidowitz, *On the Lattice Distortion Problem*][BDS], 2016, for background on Seysen basis reduction.

[FKR]: https://doi.org/10.1006/eujc.1999.0326
[BL]: https://doi.org/10.1007/s002080050217
[CF]: https://arxiv.org/abs/2608.27247
[BDS]: https://arxiv.org/abs/1605.03613
