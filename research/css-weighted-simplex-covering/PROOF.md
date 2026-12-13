# Weighted jumps, simplex covering radii, and exceptional equality cases

## Scope

We prove Conjecture C of G. Codenotti, F. Santos and M. Schymura,
[*The covering radius and a discrete surface area for non-hollow simplices*](https://arxiv.org/abs/1903.02866),
[Discrete Comput. Geom. 67 (2022), 65–111](https://doi.org/10.1007/s00454-021-00330-3),
including the equivalent boundary formulation E (their Proposition 4.17).
We give an equality criterion for C, and refute the proposed equality
characterizations in A and D. We make **no claim to the numerical inequality
in D for $k\ge2$**.

A closely related unweighted rounding argument already appears in
[@pmaster's proof of the inequality in A](https://github.com/lefttosolve2/open-math-agents/pull/128946)
(merged December 2, 2026; [statement and scope](https://lefttosolve.com/p/arxiv-1903.02866)).
That proof shifts fractional parts by integer multiples of a common
parameter and averages at jump times. In its lemma
$\texttt{weighted\_fract\_rounding}$ the frequencies are weighted, but
the cost is the **unweighted** sum of the fractional parts. We do not
claim the numerical bound in A or its consequence B. Here independent
real weights on the costs lead to C via a quadratic jump identity. The
sharpness conditions are important even for the unweighted case.

## 1. Statement and volume normalization

Write $\mu(S)=\min\{r\ge0:rS+\mathbb Z^d=\mathbb R^d\}$.
Suppose $S=\operatorname{conv}(v_0,\ldots,v_d)$ is a full-dimensional
simplex, $0\in S$, no $v_i$ is zero, and each vertex direction is rational:
$v_i=u_i/p_i$ with $u_i\in\mathbb Z^d$ primitive and $p_i>0$ real.
Let $\pi_i$ be a rank-$(d-1)$ linear map with kernel $\mathbb R u_i$.
Put

$$
V=\operatorname{Vol}_{\mathbb Z^d}(S),\qquad
A_i=\operatorname{Vol}_{\pi_i\mathbb Z^d}(\pi_i S).
$$

These are normalized volumes: in dimension $m$ take $m!$ times
Euclidean volume divided by the covolume of the indicated lattice.
In particular $A_i$ uses the **projected** lattice, not the intrinsic
lattice of the opposite facet. In dimension zero a point has volume one.
Let $I$ index the facets containing 0, with facet $i$ opposite $v_i$.

**Theorem.** Under these hypotheses,

$$
\mu(S)\ \le\ \frac{1}{2V}\sum_{i\notin I}A_i
                +\frac{1}{V}\sum_{i\in I} A_i.                 \tag{1}
$$

For $0\in\operatorname{int} S$, $I$ is empty and the right side is
exactly $\operatorname{Surf}_{\mathbb Z^d}(S)/(2V)$ of Conjecture C.
In general (1) is Conjecture E.

For each $i$ let $\lambda_i=|\det(u_j:j\ne i)|$ and set
$D=\sum_i\lambda_i p_i$. The matrix of columns $u_i$ has rank $d$,
and its kernel contains a nonzero nonnegative vector, by the barycentric
coordinates of 0. Thus the signed maximal-minor vector, up to overall
sign, is $\lambda$, and $\sum_i\lambda_i u_i=0$. In particular $D>0$,
the barycentric coordinates of 0 are $\lambda_i p_i/D$, and
$I=\{i:\lambda_i=0\}$.

Splitting $S$ into pyramids based at 0 gives

$$
V=\sum_j\frac{\lambda_j}{\prod_{h\ne j}p_h}
  =\frac{D}{\prod_h p_h}.
$$

Zero-volume pyramids cause no problem when 0 is on the boundary.
As $0$ is not a vertex, the projected opposite facet contains 0 and
equals $\pi_i S$. It is a $(d-1)$-simplex: the line from $v_i$ via 0
meets that facet, and is not parallel to its affine hull. Split this
simplex at 0 in turn. Completing the primitive $u_i$ to an integral
basis, then projecting the other basis vectors, gives a basis of
$\pi_i\mathbb Z^d$. Hence the normalized determinant of the projected
columns indexed by $h\ne i,j$ is the absolute determinant obtained by
adjoining $u_i$ to the corresponding unprojected columns. This yields

$$
A_i=\sum_{j\ne i}\frac{\lambda_j}{\prod_{h\ne i,j}p_h}
    =\frac{D-\lambda_i p_i}{\prod_{h\ne i}p_h},
\qquad
\frac{A_i}{V}=p_i-\frac{\lambda_i p_i^2}{D}.                    \tag{2}
$$

For $d=1$ the same formula follows immediately from primitivity on the
line. In particular (1) asks for the bound

$$
B=\sum_{i\in I}p_i+
 \frac12\left(\sum_{i\notin I}p_i-\frac{\sum_i\lambda_i p_i^2}{D}\right).
                                                                    \tag{3}
$$

## 2. A quadratic identity for the jumps

For any $x\in\mathbb R^d$ choose real coefficients $c_i$ with
$x=\sum_i c_i u_i$. Write $\{s\}=s-\lfloor s\rfloor$. For any real $t$,

$$
\sum_i p_i\{c_i+t\lambda_i\}v_i
=\sum_i\{c_i+t\lambda_i\}u_i\ \equiv\ x\pmod{\mathbb Z^d}.
$$

Because $0\in S$, it suffices to make the sum of these nonnegative
coefficients at most $B$. The terms with $i\in I$ are constant and
cost at most $\sum_{i\in I}p_i$. For the others put

$$
f(t)=\sum_{i\notin I}p_i\{c_i+t\lambda_i\}.
$$

This right-continuous function on $\mathbb R/\mathbb Z$ has mean
$\frac12\sum_{i\notin I}p_i$, slope $D$ between events, and downward
jumps of sizes

$$
J_s=\sum_{i\notin I:\,c_i+s\lambda_i\in\mathbb Z}p_i.
$$

Here $s$ ranges over the distinct event times in one period. Each
nonconstant coordinate fires $\lambda_i$ times, so
$\sum_s J_s=D$ and

$$
\sum_s J_s^2\ \ge\ \sum_i\lambda_i p_i^2,                      \tag{4}
$$

strictly if any two coordinates fire simultaneously. The total continuous
increase of $f^2$ equals the sum of its losses at jumps. Thus

$$
D\sum_{i\notin I}p_i
=2D\int_0^1 f(t)\,dt
=\sum_s \left[(f(s)+J_s)^2-f(s)^2\right]
=2\sum_s J_s f(s)+\sum_s J_s^2.                               \tag{5}
$$

The minimum of $f$ is no larger than the average of its post-jump
values with weights $J_s/D$. By (4) and (5) this is at most the
parenthesized term in (3) divided by two. This proves (1).

## 3. Equality and exact covers of a cycle

Assume now $0\in\operatorname{int} S$. For each choice of coefficients,
$\min_t f(t)=B$ if and only if

1. no two coordinates fire simultaneously, and
2. for each event at which $i$ fires, the cyclic time gap since the
   preceding event is $p_i/D$.

Indeed (4) must be sharp and the weighted average of all post-jump
values must equal their minimum. Constancy of those values is exactly
the gap condition, by the intervening slope $D$.

To apply this test to the **actual** covering radius, let
$M=\sum_i\mathbb Z u_i$, a full-rank sublattice. For each
$z\in\mathbb Z^d/M$ choose a representative and write
$x+z=\sum_i c_i^{(z)}u_i$; let $f_z$ use these coefficients. Then

$$
\min_{w\in\mathbb Z^d}\gamma_S(x+w)
=\min_{z\in\mathbb Z^d/M}\min_{t\in\mathbb R/\mathbb Z} f_z(t),   \tag{6}
$$

where $\gamma_S(y)=\inf\{r\ge0:y\in rS\}$. In fact, a nonnegative
combination of $u_i$ with coefficients $a_i$ costs $\sum_i p_i a_i$,
and minimizing these costs for a fixed point gives its gauge.
For the coset $x+z+M$ all representing coefficient vectors are
$c^{(z)}+t\lambda+n$, with $n\in\mathbb Z^{d+1}$, since the kernel
is exactly $\mathbb R\lambda$. For fixed $t$ the cheapest nonnegative
choice takes fractional parts. This proves (6).

The maximum of the left side over $x$ is $\mu(S)$ and is attained:
the gauge is continuous and coercive, so locally only finitely many
lattice translates are relevant, and the quotient torus is compact.
Since every inner minimum in (6) is at most $B$, equality in (1)
holds precisely when some $x$ satisfies the two event conditions for
**all** the cosets $z$.

In particular, suppose $p_i=1$ for every $i$ and $M=\mathbb Z^d$.
Then $\mu(S)=d/2$ if and only if each $\lambda_i$ divides
$D=\sum_i\lambda_i$ and the group $\mathbb Z/D\mathbb Z$ can be
partitioned into one residue class modulo $D/\lambda_i$ for each $i$.
Indeed all $D$ events must be equally spaced. After rotating the clock,
the events of $i$ lie on this grid with spacing $1/\lambda_i$, giving
the stated class. Conversely for a class with representative $r_i$
choose $c_i=-\lambda_i r_i/D$ and $x=\sum_i c_i u_i$. The two
conditions hold, and (6) gives the desired lower bound as well as the
upper bound.

## 4. Exceptional equality examples

In dimension four take

$$
T=\operatorname{conv}(-2e_1-e_2-e_3-e_4,\ e_1,e_2,e_3,e_4).
$$

All vertices are primitive and generate the lattice,
$\lambda=(1,2,1,1,1)$, $D=6$. Place the two events of coordinate 1
at $0,3/6$, and the four singleton events at $1/6,2/6,4/6,5/6$.
Section 3 proves $\mu(T)=2$.

The only interior lattice point is 0. Indeed if $b_i>0$ are barycentric
coordinates of such a point, $b_j-\lambda_j b_0\in\mathbb Z$ for
$1\le j\le4$, hence $6b_0\in\mathbb Z$. The four coordinates indexed
by $0,2,3,4$ all equal $b_0$, so $b_0<1/4$. Thus $b_0=1/6$,
$b_1=1/3$, as claimed.

The standard terminal simplex in dimension $a$ is
$\operatorname{conv}(-\mathbf 1_a,e_1,\ldots,e_a)$, of normalized
volume $a+1$. The direct sums used in the conjectures have multiplicative
normalized volume, including when a translated summand contains 0 only
on the boundary. Indeed for bodies $K,L$ of dimensions $a,b$ containing
0 in complementary spaces the section of
$K\oplus L=\operatorname{conv}((K,0),(0,L))$ above $x\in K$ is
$(1-\gamma_K(x))L$. The distribution of $\gamma_K(x)$ for uniform
$x\in K$ has CDF $s^a$ on $[0,1]$, since its sublevel set is $sK$.
Thus the volume factor relative to the product is
$\int_0^1 a s^{a-1}(1-s)^b ds=a!b!/(a+b)!$, canceled by the
factorials in normalized volume for the direct-sum lattice. Translations
and unimodular maps preserve volume. The possible normalized volumes
from partitions of dimension four are therefore

$$
5,\quad 8,\quad 9,\quad 12,\quad 16.
$$

But $T$ has normalized volume 6 by the volume calculation in Section 1.
Thus its equality refutes the proposed characterization in Conjecture A
and the $k=1$ characterization in Conjecture D.

For any $k\ge2$ take $P_k=T\oplus[-1,k]$ in dimension five. The
gauge of a direct sum of bodies with interior origin is the sum of the
two gauges; minimization over the two independent lattice coordinates
and then maximization over the two tori give additivity of covering
radius (also Codenotti–Santos–Schymura, Corollary 2.2). Hence

$$
\mu(P_k)=2+\frac1{k+1}=\frac{5-1}{2}+\frac1{k+1}.
$$

An interior lattice point projects to an interior lattice point of $T$,
so has first four coordinates zero; precisely the $k$ integers in
$(-1,k)$ in the final coordinate give interior points. The normalized
volume $6(k+1)$ is not $k+1$ times any of the five volumes above, as
would be required by a construction using the specified segment and
standard terminal simplices. Even allowing multiple copies of the
specified segment would give at least $4(k+1)^2$ with two copies,
$3(k+1)^3$ with three, $2(k+1)^4$ with four, or $(k+1)^5$ with five,
all larger. Using only standard terminal simplices would instead have
radius $5/2$ by additivity (each such simplex has radius half its
dimension by Section 3). This refutes the proposed equality characterization in D
for each $k\ge2$, without settling the corresponding numerical bound.
