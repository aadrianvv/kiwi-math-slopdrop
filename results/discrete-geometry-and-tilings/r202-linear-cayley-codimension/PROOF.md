# The optimal linear coefficient for Cayley decompositions

> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/r202.md). This is an internal review of a proposed proof, not a formal verification or external peer review.

## Result and conventions

Let $P$ be an $n$-dimensional lattice polytope, using lattice coordinates in its affine span. Define $s$ by
$$
\sum_{j\ge0}\#(jP\cap\mathbb Z^n)t^j=\frac{h_P^*(t)}{(1-t)^{n+1}},
\qquad s=\deg h_P^* .
$$
A lattice Cayley decomposition into $\ell$ summands identifies $P$ by an affine lattice isomorphism with
$\operatorname{conv}\bigcup_{i=1}^\ell(P_i\times\{e_i\})$,
where the $P_i$ are nonempty lattice polytopes in the same $\mathbb R^{n+1-\ell}$ and the last coordinates lie in the affine lattice $\sum_i x_i=1$ in $\mathbb Z^\ell$. The summands need not themselves be full-dimensional. Let $C(P)$ be the maximum possible $\ell$, counting the trivial decomposition with one summand. Put
$$
q(P)=n+1-C(P).
$$
This is the smallest kernel dimension of an affine lattice projection onto a unimodular simplex. Let $Q(s)$ denote the supremum of $q(P)$ over all dimensions at degree $s$, and $Q_\Delta(s)$ the corresponding quantity for lattice simplices.

**Theorem.** For $s\ge1$ we have $Q(s)\le4s-2$. As $s\to\infty$,
$$
4s-O\!\left(s^{2/3}(\log s)^{1/3}\right)
   \ \le\ Q_\Delta(s)\ \le\ Q(s)\ \le\ 4s-2.                  \tag{1}
$$
In particular the optimal asymptotic coefficient is $4$ in both classes. This does not determine the exact supremum for each finite $s$. In degree zero $q(P)=0$.

The [width-one companion](WIDTH-ONE.md) proves a different statement: $n>2s$ already forces a decomposition with at least two summands. It is independent of the argument for (1).

## Prior work and what is new

[Haase, Nill and Payne, Theorem 1.2](https://arxiv.org/pdf/0804.3667#page=2) give the general bound $q(P)\le(s^2+19s-4)/2$. Their [Theorem 3.1](https://arxiv.org/pdf/0804.3667#page=6) gives $q(P)\le 2s-1$ for Gorenstein polytopes of positive degree, a restricted class. Their method of exceptional barycentric coordinates motivates the upper bound here. [Haase, Nill and Paffenholz, *Lattice Polytopes*, March 2026 draft, p. 159](https://www2.mathematik.tu-darmstadt.de/~paffenholz/daten/preprints/20260324_Lattice_Polytopes.pdf#page=167) discuss the lack of a general linear bound after Theorem 7.28.

[Higashitani, Berlin workshop, December 2016, slides 7–8](https://www.mi.fu-berlin.de/en/math/groups/discgeom/Events/Lattice_Poly_Workshop/Files/Slides/Higashitani.pdf#page=7) distinguished the weak width question from the sharp length problem. In [*Lattice simplices of maximal dimension with a given degree*, v2, April 2017, Conjecture 5.4](https://arxiv.org/pdf/1605.00273v2#page=12), he proposed that for $n>(17s-4)/6$ there should be at least $n+1-\lfloor(17s-4)/6\rfloor$ summands, equivalently $q(P)\le\lfloor(17s-4)/6\rfloor$. The lower bound in (1) **disproves the modified conjecture**, even for simplices.

Higashitani had already refuted the stronger proposed bound with $2s$ in place of $(17s-4)/6$. The use of binary codes and the finite-group description of Cayley blocks also appear in his work. The construction here chooses codes controlling both the largest word weight and the smallest dependence of the columns. It works at every sufficiently large prescribed degree. See the [literature assessment](../../../review/reports/r202.md#5-prior-work) for distinctions between these problems.

### Projection criterion

We use the following elementary equivalence. A decomposition into $\ell$
summands is equivalent to an affine lattice map taking $P$ onto
$\operatorname{conv}(e_1,\ldots,e_\ell)$ in the sum-one hyperplane with
its standard affine lattice. In one direction project the Cayley sum
onto the labels. Conversely, every vertex must map to a vertex, since
these are the only lattice points of the target simplex. Each label
occurs. Differences of chosen lifts of the labels split the map on
translation lattices, and taking the convex hull of the fibers over the
labels in these coordinates gives the Cayley sum. Equivalently one can
use $\ell$ integer-valued affine functions, nonnegative on $P$ and
summing to one, with each function nonzero somewhere on $P$.

## 1. Lower bound: sparse dependencies and balanced words

This part is independent of the upper bound. Choose binary columns
$a_1,\ldots,a_m\in\mathbb F_2^r$ with $\sum_i a_i=0$. Define

$$
B=\{(\langle u,a_i\rangle)_{i=1}^m:u\in\mathbb F_2^r\},
\qquad \Lambda=\mathbb Z^m+\tfrac12 B,
$$

where the bits are lifted to $0,1$. This is a lattice (addition of
lifts differs from binary addition by even integers). Each word has even
weight, so $h(x)=\sum x_i$ is integer-valued on $\Lambda$.
The simplex $S=\operatorname{conv}(e_1,\ldots,e_m)$ is taken in
$h=1$ with affine lattice

$$
\Lambda\cap\{h=1\}=e_m+(\Lambda\cap\ker h).
$$

A lattice basis of the translation lattice identifies this with an
ordinary lattice simplex of dimension $m-1$. Because $h(e_m)=1$, the
homogenized lattice is exactly $\Lambda$. Every nonnegative lattice
vector has a unique decomposition into a nonnegative integer vector
and a half-word $b/2$, $b\in B$, the latter being the representatives
in the half-open fundamental box $[0,1)^m$. Hence

$$
\sum_{j\ge0}|jS\cap\Lambda|t^j
  =\frac{\sum_{b\in B}t^{\operatorname{wt}(b)/2}}{(1-t)^m},
\quad
\deg h^*_S=\tfrac12\max_{b\in B}\operatorname{wt}(b).          \tag{2}
$$

An affine lattice map to a unimodular simplex partitions the indices
into nonempty blocks according to vertex labels. The affine label
coordinate for a block $J$ is $\sum_{i\in J} x_i$ on $h=1$, because
it has the prescribed values at the $m$ affinely independent vertices.
It is integral on the affine lattice if and only if it is integral on
$\Lambda$ (subtract an integer multiple of $e_m$). By the half-word
description this is equivalent to

$$
\sum_{i\in J}a_i=0.                                             \tag{3}
$$

Conversely a partition with (3) gives a lattice map, so $C(S)$ is the
maximum number of zero-sum blocks. This is the binary case of the
Cayley criterion in [Higashitani, Proposition 5.1](https://arxiv.org/pdf/1605.00273v2#page=11).

For large $m$ put
$r=\lceil m^{1/3}(\log m)^{2/3}\rceil$ and
$g=\lfloor r/(3\log_2 m)\rfloor$, using natural logarithms except
where indicated. Choose the first $m-1$ columns independently and
uniformly, and the final one to make the total zero. For any nonempty
proper subset of columns its sum is uniform: if the last column occurs,
use the nonempty complement. Thus the probability of a zero-sum subset
of size between $1$ and $g$ is at most
$g m^g 2^{-r}=o(1)$.

For fixed nonzero $u$, the first $m-1$ bits of its word are independent
fair bits. The probability their weight exceeds
$(m-1)/2+\sqrt{mr}$ is at most $\exp(-2mr/(m-1))$ by the elementary
binomial tail bound. Indeed the moment generating function for their
centered sum at $t>0$ is
$\cosh(t/2)^{m-1}\le\exp((m-1)t^2/8)$, and one optimizes Markov's
inequality. Summing over at most $2^r$ choices of $u$ still gives $o(1)$.
Therefore both desired properties hold for some choice. By (2) and (3)
its degree $s_0$ and length satisfy

$$
s_0\le \frac{m+1}{4}+\frac{\sqrt{mr}}2,\qquad
C(S)\le \frac{m}{g+1}.                                       \tag{4}
$$

To realize every large prescribed degree $s$, choose
$m=\lfloor 4s-20s^{2/3}(\log s)^{1/3}\rfloor$. Then (4) gives
$s_0\le s$ for all sufficiently large $s$, since
$\sqrt{mr}/(s^{2/3}(\log s)^{1/3})\to4^{2/3}$.
If $s_0<s$, append $2(s-s_0)$ copies of a new basis column in an
extra binary dimension, extending the old columns by zero. The sum
is still zero and the maximum word weight increases by exactly
$2(s-s_0)$, since the new bit is independent of the old ones.
In any block partition the nonempty intersections with the old
indices give a zero-sum partition of those indices by projection.
There are at most $m/(g+1)$ such blocks, and at most $2(s-s_0)$
blocks using only new indices. Thus the enlarged simplex, of dimension
$m+2(s-s_0)-1$ and degree exactly $s$, has

$$
q\ \ge\ m-\frac{m}{g+1}
  =4s-O\!\left(s^{2/3}(\log s)^{1/3}\right).
$$

In particular its dimension exceeds $(17s-4)/6$ for large $s$, and
the claimed length in Conjecture 5.4 is impossible.

## 2. Upper bound: two simultaneous support budgets

Take an arbitrary lattice $n$-polytope $P$ in the hyperplane of height
one in $\mathbb R^{n+1}$, with homogenized lattice $\mathbb Z^{n+1}$.
Let $m=n+1$ and $\sigma$ be its cone. By [Ehrhart reciprocity](https://www2.mathematik.tu-darmstadt.de/~paffenholz/daten/preprints/20210628_Lattice_Polytopes.pdf#page=91) the least
height of an interior lattice point of $\sigma$ is $m-s$: the generating
function for interior points has numerator $t^m h_P^*(1/t)$ and
denominator $(1-t)^m$.

Choose vertices $v_1,\ldots,v_m$ maximizing the absolute determinant,
and let $b_i(y)$ denote the linear coordinates of $y$ in this basis.
Then $\sum_i b_i(y)$ is the height. For any vertex $w$ of $P$,
Cramer's rule and maximality give

$$
|b_i(w)|\le 1.                                                \tag{5}
$$

Let $F$ consist of indices $i$ for which $b_i$ is not integral on
the ambient lattice. Define

$$
A=\max_{z\in\mathbb Z^m}\sum_{i=1}^m\{-b_i(z)\},
\qquad T=s-A,
$$

where braces are fractional parts. These sums are integers, and only
finitely many residue vectors occur since the matrix of the $v_i$ is
integral and nonsingular. Uniformly averaging over the finite quotient
$\mathbb Z^m/\sum_i\mathbb Z v_i$, the fractional part in a coordinate
of order $a$ is uniform on $0,1/a,\ldots,(a-1)/a$. For $i\in F$,
$a\ge2$, so the mean is at least $1/4$. Consequently

$$
|F|\le 4A,\qquad\text{strictly if }F\ne\varnothing,            \tag{6}
$$

since the all-zero residue occurs.

Choose a maximizing $z$ and put $r_i=1-\{-b_i(z)\}\in(0,1]$.
Then $r=\sum_i r_i v_i$ is a lattice point, because its coordinates
differ from those of $z$ by integers. It is interior to $\sigma$ and
has height $m-A$. In particular $T\ge0$. Every coordinate outside
$F$ has $r_i=1$.

Suppose $y=\sum_{j=1}^k t_j w_j$ for vertices $w_j$ of $P$ and
$t_j>0$. Denote by $N(y)$ and $R(y)$ the sets of indices **outside**
$F$ where $b_i(y)$ is negative and positive, respectively. Then

$$
|N(y)|\le T,\qquad |R(y)|\le T+k.                             \tag{7}
$$

For the first inequality discard from $r$ the terms indexed by $N(y)$,
each of which has coefficient one. This lattice point is interior:
subtracting a sufficiently small positive multiple of $y$ makes all
its coordinates strictly positive, including every discarded one, and
adding back a cone point preserves interiority. Thus its height
$m-A-|N(y)|$ is at least $m-s$.

For the other inequality discard the terms indexed by $R(y)$ and add
$\sum_{j=1}^k w_j$. The resulting lattice point is interior too: the
discarded version of $r$ plus $\varepsilon y$ has strictly positive
coordinates for small enough $\varepsilon>0$, and the remaining
$\sum_j(1-\varepsilon t_j)w_j$ lies in the cone. Its height is
$m-A-|R(y)|+k$, proving (7). In both constructions coordinates where
$b_i(y)=0$ have not been discarded.

## 3. Greedy selection without cancellations

Start with $y=0$. At each step add a sufficiently small positive
multiple of a vertex $w$ so that every previously nonzero coordinate
of $y$ retains its sign. Thus the support outside $F$ grows by exactly
the new indices outside $F$ where $w$ is nonzero, and each such index
gets its sign from $w$.

First continue while a vertex with at least two new indices is
available. If there are $k$ steps, then by (7)

$$
2k\le |N(y)|+|R(y)|\le 2T+k,
$$

so $k\le2T$ and at this stage $|R(y)|\le3T$. Next continue while
some vertex has a **negative** new coordinate outside $F$. Each such
step adds exactly one new index, with negative sign, since the
first stage has stopped and supports only grow. In particular $R(y)$
does not change during the second stage, and at its end (7) still
bounds $|N(y)|$ by $T$. Both stages terminate since each step grows
the support.

Let $E=F\cup N(y)\cup R(y)$ at the end. Then
$|E|\le |F|+4T\le4s$. If $F\ne\varnothing$ this is strict by (6).
If $F=\varnothing$ and the first stage made a step, the very first
vertex selected had at least three nonzero coordinates: by (5) they
are all $\pm1$ and sum to one, so two are impossible. Thus
$2k+1\le 2T+k$, improving the bound on $|R(y)|$ by one. If $F$ is
empty and the first stage made no step, $|E|\le T=s$ directly.
Hence $|E|\le4s-1$ when $s\ge1$, and $E=\varnothing$ when $s=0$.

For every vertex of $P$ the coordinates outside $E$ are nonnegative
integers with at most one nonzero entry, necessarily one by (5).
These coordinates are integral on the lattice. If $E$ is nonempty,
use them as singleton labels, together with the last label
$1-\sum_{i\notin E} b_i$ on the height-one hyperplane. Each singleton
occurs at its basis vertex, and the last label occurs at any $v_i$
with $i\in E$. This gives $m-|E|+1$ summands and $q(P)\le |E|-1$.
If $E$ is empty use the $m$ singleton labels alone, giving $q(P)=0$.
Thus $q(P)\le4s-2$ for $s\ge1$, proving (1).

## Reproducibility

No computation is required. The probabilistic construction is an existence proof by two explicit union bounds; it does not assume a successful search for a code.
