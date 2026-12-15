# The Sylvester growth rate for lattice volume at fixed Ehrhart degree

> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/r293.md). This is an internal review of a proposed proof, not a formal verification or external peer review.

Write $s$ for the degree of the Ehrhart $h^*$-polynomial of a lattice
polytope $P$, and $k=h_s^*$ for its leading coefficient. The ambient
dimension $n$ is unrestricted. Write $\operatorname{Vol}$ for normalized
volume, so $\operatorname{Vol}(P)=n!\operatorname{vol}_n(P)$ in affine
lattice coordinates, with $\operatorname{vol}$ denoting Lebesgue measure.
Set

$$
L_0=1,\qquad a_j=1+L_{j-1},\qquad L_j=a_j L_{j-1}\quad(j\ge1).
$$

Thus $a_j$ are the Sylvester numbers $2,3,7,43,\ldots$.

**Theorem.** For $s,k\ge1$, let $V(s,k)$ be the largest normalized
volume at these parameters over all dimensions. Then

$$
(k+1)L_{s-1}^2\ \le\ V(s,k)\
 \le\ k\,\exp\!\big(O(s\log(s+1))\big)L_{s-1}^2,                \tag{1}
$$

with an absolute implied constant. In particular, uniformly in $k\ge1$,

$$
2^{-s}\log\frac{V(s,k)}{k+1}
\ \longrightarrow\ \lim_{j\to\infty}2^{-j}\log L_j>0 .
$$

Indeed $L_{j+1}=L_j^2(1+1/L_j)$, so the positive increments of the
scaled logarithms are summable. The result is a leading logarithmic
asymptotic, **not** a determination of the exact maximum. In degree zero
the $h^*$-polynomial is 1 and the normalized volume is 1.

The finiteness of $V(s,k)$ was proved by Haase, Nill and Payne,
[*Cayley decompositions of lattice polytopes and upper bounds for
$h^*$-polynomials*](https://arxiv.org/abs/0804.3667), Theorems 1.1 and
4.1, answering a conjecture of Batyrev. Their explicit bound uses
a quadratic dimension parameter. Here we combine a linear Cayley bound,
a transfer lemma for **dilations**, and a way of retaining arbitrarily
many Cayley summands at full scale when passing from real to integral
sections. The only input from the companion manuscript
[*The optimal linear coefficient for Cayley decompositions*](../../results/discrete-geometry-and-tilings/r202-linear-cayley-codimension/PROOF.md) is the
following statement: $P$ has a Cayley presentation in common kernel
dimension $q\le4s-2$ for $s\ge1$. With just the older quadratic bound
of Haase–Nill–Payne, the argument below still gives the same limit,
with $O(s^2\log(s+1))$ instead of $O(s\log(s+1))$ in (1).

For comparison, the [November 2026 manuscript of Liu, Tang, Tao and Zhang](https://github.com/Jinlong-Tang/Zaks-Perles-Wills-Volume-Conjecture/blob/0164bcae0ed695328af3c55733c514e9c6a90724/general_zpw7.tex#L249-L257) states a sharper, exact extremal theorem for lattice polytopes in dimension $n\ge4$ with $k\ge1$ interior lattice points. This is the degree-$n$ case here. Their bound applied instead to $(n+1-s)P$ retains a Sylvester factor indexed by $n$, not $s$. We neither use that theorem nor claim priority in the degree-equals-dimension case. The sharp logarithmic scale with no dimension bound is the subject here.

## 1. A directional lemma at integral dilation

Let $Q\subset\mathbb R^b$ be a full-dimensional lattice polytope and
$r\ge1$ an integer such that $\operatorname{int}(rQ)$ has a lattice
point. For every $a\in Q$ there exist $x\in\operatorname{int}(rQ)
\cap\mathbb Z^b$, $y\in Q$ and $0<\lambda\le1$ with

$$
x=\lambda a+(r-\lambda)y,\qquad
\lambda\ge 1/L_{\max(0,b-r+1)}.                               \tag{2}
$$

**Proof.** Maximize $\lambda\in[0,1]$ in this representation over
$x,y$, ignoring the proposed lower bound. Compactness gives a maximum
and interiority gives positivity. If $\lambda=1$ we are done, including
in dimension zero. Otherwise the residual $y$ lies on the boundary of
$Q$, since an interior residual permits increasing $\lambda$. Among
the maximizers choose one for which the smallest face containing
$y$ has largest dimension. Call this proper face $F$ and write

$$
x=\lambda a+\sum_{i=1}^{t}\beta_i v_i,\qquad
t\le b,\quad \beta_1\ge\cdots\ge\beta_t>0,\quad
\sum_i\beta_i=r-\lambda
$$

using vertices $v_i$ of $F$, by Carathéodory. Every $\beta_i\le1$.
Otherwise replace one unit of $v_i$ by a vertex outside $F$.
The resulting point is still integral and interior to $rQ$: a supporting
hyperplane of $Q$ containing its normalization by $r$ would contain
$a$ and all the original vertices used, hence $x/r$. The new residual
has all the old vertices with positive coefficients and also a vertex
outside $F$, contradicting the choice of $F$ (or maximality of
$\lambda$ if the residual is interior).

For $1\le j\le t$ we claim

$$
\prod_{i\le j}\beta_i\ \le\ r-\sum_{i\le j}\beta_i.            \tag{3}
$$

On the index-$r$ sublattice of $\mathbb Z^j$ with
$\sum_i z_i\equiv0\bmod r$, use the linear map
$z\mapsto (z_i-u\beta_i)_{i\le j}$, $u=(\sum_i z_i)/r$.
Its determinant is $1-(\sum_{i\le j}\beta_i)/r$, so the image
lattice has covolume equal to the right side of (3).
If (3) fails, Minkowski's theorem on the open symmetric box gives
a nonzero such $z$ with $|z_i-u\beta_i|<\beta_i$ for all $i\le j$.
Since $\beta_i\le1$, we have $u\ne0$, and we may choose its sign
positive. Now

$$
x'=(1+u)x-\sum_{i\le j}z_i v_i
$$

is an interior lattice point of $rQ$: all coefficients are positive
on the old list, and their sum is $(1+u)r-ur=r$. Its coefficient on
$a$ is larger, contradicting maximality. If this coefficient exceeds
one we may absorb the excess into the residual and use one.

Compare $\beta$ with the list of $r-1$ ones followed by
$1/a_1,1/a_2,\ldots$. No initial sum of $\beta$ exceeds the
corresponding initial sum of this list. Indeed a first violation
must occur at $j\ge r$. Among the first $j$ terms, the sum of any
number of smallest terms of $\beta$ is then at least the corresponding
sum of smallest comparison terms, by subtraction of prior initial sums.
This implies the product inequality in the same direction: for example,
the sum of entries truncated above at any $v\in(0,1]$ is the minimum
over $i=0,\ldots,j$ of the sum of the $i$ smallest entries plus
$(j-i)v$. Apply this comparison to
$\log u=(u-1)+\int_0^1(\min(u,v)-v)v^{-2}\,dv$ for $0<u\le1$.
The comparison product is $1/L_{j-r+1}$, whereas at a violation
the right side of (3) is smaller. This proves the claimed initial-sum
comparison. As $\sum\beta_i=r-\lambda$, it implies (2). $\square$

## 2. Cayley coordinates and the volume comparison

In affine lattice coordinates write

$$
P=\operatorname{conv}\bigcup_{i=1}^{\ell}(P_i,e_i)
   \subset\mathbb R^q\times\{u\in\mathbb R^\ell:\sum u_i=1\},
\qquad n=q+\ell-1,\qquad s\le q\le 4s-2.
$$

Here $P_i\subset\mathbb R^q$ are lattice polytopes, possibly points;
the lattice in the label hyperplane is its intersection with
$\mathbb Z^\ell$. The lower bound $s\le q$ follows from the positive
label condition below. A point of $rP$ with labels $u_i\ge0$ summing
to $r$ has first coordinate in $\sum u_iP_i$, the Minkowski sum.
For positive labels a point is interior precisely if its first coordinate
is interior to this sum. More generally, over the interior of a linear
projection, the relative interior of the fiber is the intersection with
the interior of the body: a supporting functional at a fiber-interior
point must vanish in the fiber directions and thus support the image.
The converse follows by openness. These statements use the full affine
spaces of the respective body and image.

By Ehrhart reciprocity the first positive dilation with interior lattice
points is

$$
r=n+1-s=\ell+q-s,
$$

and their number there is $k$: the interior generating function has
numerator $t^{n+1}h_P^*(1/t)$ over $(1-t)^{n+1}$. Each interior lattice
point at level $r$ has positive integral labels, so $r\ge\ell$.

Put $K=\sum_iP_i$, full-dimensional in $\mathbb R^q$. The following
exact slice identity and comparison have no loss depending on $\ell$:

$$
\operatorname{Vol}(P)
=n!\int_{\substack{u_i\ge0\\\sum u_i=1}}
   \operatorname{vol}_q\!\left(\sum_i u_iP_i\right)\,du
\ \le\ 2^q(q!)^2 \operatorname{vol}_q K.                       \tag{4}
$$

Here $du$ means ordinary Lebesgue measure in the first $\ell-1$
labels, omitting the last, as required by the affine lattice. A
zero-dimensional integral has mass one. For an elementary proof of
the bound, use a maximum-volume real simplex in $K$ to make an affine
coordinate change sending its vertices to $0,e_1,\ldots,e_q$.
Maximality gives the transformed $K$ inside $[-1,1]^q$ by the
determinant replacement test. The inverse absolute Jacobian is
at most $q!\operatorname{vol}_q K$, since the chosen simplex lies
in $K$. Write $w_{ji}$ for the coordinate widths of the linearly
transformed $P_i$; then $\sum_i w_{ji}\le2$. Bound the transformed
integrand by $\prod_{j=1}^q\sum_i u_iw_{ji}$, and expand. Each
monomial with exponents $b_i$ of sum $q$ integrates to
$\prod b_i!/n!\le q!/n!$ by the simplex beta integral, while the
sum of the coefficients is at most $2^q$. This proves (4).

## 3. A covering bound and a core of polynomial size

Write $\mu(B)$ for the covering radius of a full-dimensional convex
body relative to its lattice, and $w(B)$ for the minimum of its widths
in nonzero dual lattice directions. We use only a crude polynomial
estimate, in dimension $p\ge1$:

$$
\mu(B) w(B)\le 8p^{5/2}.                                      \tag{5}
$$

For completeness, put $B$ between the standard simplex and
$[-1,1]^p$ by the same real change of coordinates as in (4), now
carrying along the translation lattice $\Gamma$. Let $b$ be the
Euclidean length of a shortest nonzero dual lattice vector.
For $u\ge 2\sqrt p/b$ the periodic Gaussian
$\sum_{\gamma\in\Gamma}\exp(-\pi\|x-\gamma\|^2/u^2)$
lies between $3/4$ and $5/4$ times $u^p/\det\Gamma$.
Indeed its Fourier coefficients at $\xi\in\Gamma^*$ are
$(u^p/\det\Gamma)e^{-\pi u^2\|\xi\|^2}$ by integrating over a
fundamental cell and using the Gaussian transform. The absolutely
convergent nonconstant series has relative size at most
$\sum_{j\ge1}(2j+3)^p e^{-4\pi p j^2}<1/4$: in the shell
$jb\le\|\xi\|<(j+1)b$ use disjoint balls of radius $b/2$.
Comparing the sums at $u=2\sqrt p/b$ and $\sqrt2u$, their ratio
is at least $(3/5)2^{-p/2}$ and at most
$\exp(-\pi\operatorname{dist}(x,\Gamma)^2/(2u^2))$.
Thus every point is within $u\sqrt p=2p/b$ of $\Gamma$.
Our transformed body contains $[0,1/p]^p$, so its covering radius is
at most $4p^2/b$, and its lattice width is at most $2\sqrt p\,b$.
This proves (5).

Set $B_0=16q^3$. Separate a nonempty set $H$ of
$h\le 1+B_0 q^2$ labels, called the core, from the remaining labels
so that, after lattice translations of individual summands,

$$
K=A+R,\qquad A=\sum_{i\in H}P_i,\quad R=\sum_{i\notin H}P_i
   \subseteq W,\qquad \tfrac12 R+(W\cap\mathbb Z^q)=W.         \tag{6}
$$

Here $W$ is the span of the remaining summand directions, and an
empty sum is $\{0\}$. Translating $P_i$ by lattice vectors $z_i$
is the unimodular shear $(x,u)\mapsto(x+\sum_i u_i z_i,u)$, so it
preserves the lattice data of all dilations.

Initially reserve one arbitrary label. In each round, among the
remaining summands greedily select independent lattice segment
directions, using at most one segment per summand, until no further
unused summand can enlarge their span. If they span the current
direction space $W$, try to select a second such basis from unused
summands, and so on. If $B_0$ bases succeed, keep all those summands
among the remaining labels and stop. If a selection fails, transfer all
summands selected in this round to the core, at most $B_0 q$.
The unused summands then have directions in the proper span of the
failed selection; the dimension strictly decreases. Stop also at
dimension zero. This proves the size bound. Translate each remaining
summand by the negative of a lattice vertex to lie in $W$.
When $\dim W>0$, any nonzero dual lattice direction on $W$ detects
at least one lattice segment of width at least one per basis. Widths
add in a fixed direction, so $w(R)\ge B_0$. By (5), $\mu(R)\le1/2$
in $W$, proving (6); for $W=0$ it is automatic.

## 4. The integral transfer in the original polytope

Choose unimodular coordinates on $\mathbb Z^q$ in which $W$ is the
space of the last $w=\dim W$ coordinates, possible since its lattice
is saturated. Write $Y$ for the first $q-w$ coordinates. For any
$m$ with $0\le m\le q-w$ let $\pi$ project to the first $m$
coordinates in $Y$. Further unimodular changes within the remaining
coordinates of $Y$ are allowed. Fix $y\in\pi K$ and write $K_y,A_y$
for the real fibers, identified by dropping the first $m$ coordinates.
Then $K_y=A_y+R$. We consider fibers full-dimensional in
$\mathbb R^{q-m}$.

**Transfer claim.** Some integral choice of positive labels of sum $r$
and some integral value of the first $m$ coordinates give a fiber of
$rP$ containing a translate of

$$
\alpha_m A_y+R,\qquad
\alpha_m=\frac{1}{h L_{\max(0,m-q+s)}}.                       \tag{7}
$$

Every interior point of this translate is interior in $rP$ in the
original coordinates. In particular its interior has at most $k$
points of the remaining coordinate lattice.

**Proof.** Consider the smaller projected Cayley body

$$
Q=\operatorname{conv}\bigcup_{i\in H}(\pi P_i,e_i),
\qquad \dim Q=m+h-1,\qquad r_0=h+q-s.
$$

It is full-dimensional in its affine label space since the projected
sum $\pi A=\pi K$ is full-dimensional. Lattice coordinates on this
space omit one core label, so integer points at level $r_0$ correspond
exactly to integer coordinates and integer labels of sum $r_0$.

First, $r_0Q$ has an interior lattice point. Start with any interior
lattice point of $rP$ and its labels $u_i\ge1$. Its projection to
the first $m$ coordinates is interior to
$\sum_{i\in H}u_i\pi P_i$ since the discarded summands project to
zero. Reassign all $b=\sum_{i\notin H}(u_i-1)$ extra units on
discarded labels to one core label, adding $b$ times a projected
lattice vertex of that summand to the projected point. It remains
integral and interior in the enlarged sum because it is a translate of
an interior point of the old sum. The core labels are positive and
now sum to $r_0$. This argument asserts interiority in the projection,
not that the old full lattice point admits the reassigned labels.

The point $a$ of $Q$ with all labels $1/h$ and transverse coordinate
$y/h$ belongs to $Q$ since $y\in\pi A$. Apply (2) to this $a$,
using $b$ there in the sense of dimension $m+h-1$. We get
$x\in\operatorname{int}(r_0Q)$ integral with coefficient at least
$h\alpha_m$ at $a$ because $(m+h-1)-r_0+1=m-q+s$.
By convexity take this coefficient to be exactly $h\alpha_m$.
In the **unprojected** core Cayley body the fiber above $a$
is $A_y/h$, up to the fixed coordinates. Lift the residual point
of (2) arbitrarily in that body. Thus the fiber at $x$ in the
$r_0$-dilate of the unprojected core body contains a translate of
$\alpha_m A_y$; when the residual has zero coefficient no lift is
needed.

Restore all discarded labels at **one each**. They contribute $R$,
not $\alpha_m R$, to the fiber. The full labels sum to
$r_0+\ell-h=r$ and are integral and positive. The resulting label
and transverse base point is interior to the projection of $rP$:
for these fixed labels its transverse coordinate is interior by the
choice of $x$, and the discarded summands project to zero. The
interior-fiber observation of Section 2 now proves the claim. $\square$

## 5. Counting and projection

Let $U_y$ be the projection of $A_y$ to the remaining $p=q-w-m$
coordinates in $Y$. It is also the projection of $K_y$, hence
full-dimensional there. Set $\mu(U_y)=0$ if $p=0$.

If $\mu(U_y)\le\alpha_m/2$, the set

$$
D_0=(\alpha_m/2)A_y+\tfrac12 R
$$

covers modulo the lattice in $\mathbb R^{q-m}$. Indeed first use its
projection to the remaining $Y$ coordinates to match those coordinates
modulo one, lifting in the scaled $A_y$. Then use (6) to match the
remaining $W$ coordinates. The covering radius of a convex body is
attained, by compactness modulo the lattice. Choose a measurable
fundamental domain $D\subset D_0$ by selecting the first available
representative of each class in a half-open unit cube, using the
finitely many relevant translates. In the zero-dimensional case
take the point. In particular $\operatorname{vol}_{q-m}D=1$.

Write the translate in (7) as $v+2D_0$. For any $z\in v+
\operatorname{int}D_0$ choose $f\in D$ with $z+f$ integral. Then
$z+f\in v+\operatorname{int}(2D_0)$ by convexity, so it is one
of at most $k$ lattice points, by the transfer claim. The translates
of $-D$ based at those lattice points therefore cover
$v+\operatorname{int}D_0$. Since $\alpha_m\le1$, $D_0$ contains a
translate of $(\alpha_m/2)K_y$. Comparing volumes yields

$$
\operatorname{vol}_{q-m} K_y\le k(2/\alpha_m)^{q-m}.            \tag{8}
$$

Otherwise $p\ge1$ and (5) supplies a primitive integral direction in
the remaining $Y$ coordinates of width at most $16q^3/\alpha_m$
on $U_y$, hence on $K_y$. Complete it to unimodular coordinates
of those remaining $Y$ directions. By Fubini, the current volume is
at most this width times the largest volume of the next fiber.
Choose such a fiber, which is full-dimensional in its remaining space
by positivity of the current volume. Existence follows by compactness
and upper semicontinuity of section volumes. This is a new **real
fiber of the original $K$**, so Section 4 applies afresh, including
when earlier coordinates were nonintegral.

Starting at $m=0$ and iterating, we must stop at (8) no later than
$m=q-w$. Since $1/\alpha_m$ is nondecreasing, (8) is covered by
charging all remaining dimensions at their successive rates.
Consequently

$$
\operatorname{vol}_q K
 \le k(16q^3 h)^q
       \prod_{j=0}^{q-1} L_{\max(0,j-q+s)}
 = k(16q^3 h)^q\prod_{i=1}^{s-1}L_i
 \le k(16q^3 h)^q L_{s-1}^2.                                 \tag{9}
$$

The last inequality follows from $L_{i+1}\ge L_i^2$.
Equations (4) and (9), $h\le1+16q^5$ and $q\le4s-2$ give (1)'s
upper bound. All constants are independent of $n$ and $k$.

## 6. Lower bound and endpoints

Use the $s$-simplex with vertices

$$
0,\quad a_i e_i\ (1\le i<s),\quad (k+1)L_{s-1}e_s.
$$

This is the [Zaks–Perles–Wills construction](https://arxiv.org/pdf/1803.04852v1#page=1). Its normalized volume is
$(k+1)L_{s-1}^2$. The first $s-1$ coordinates of any interior lattice
point must all be one, since the reciprocal sum is $1-1/L_{s-1}$
and increasing any of these positive integers consumes at least the
remaining slack. The last coordinate ranges from 1 to $k$. Thus
the codegree is one and (by reciprocity) the degree and leading
coefficient are exactly $s,k$. This includes the interval for $s=1$.
For $s=2$ the lower construction has volume $4(k+1)$, not asserted
to be maximal: at $k=1$ the dilated unimodular triangle $3\Delta_2$
has volume 9. As a check with unboundedly many summands, taking $\ell\ge2$ copies
of $[0,1]$ in a Cayley sum gives the product of that interval with
a unimodular $(\ell-1)$-simplex. Its codegree is $\ell$, since at
that level all labels must be one and the fiber is $[0,\ell]$.
Hence $s=1$, $k=\ell-1$, and its normalized volume is $\ell$.
These examples illustrate why the asymptotic statement does not
specify finite-degree equality.
