# New factorial speeds of permutation-tuple classes

[Gunby and Pálvölgyi, §10, p. 20 (2017)](https://arxiv.org/pdf/1707.07809#page=20) ask whether a hereditary class of $d$-tuples of permutations can have growth within exponential factors of $n^{\alpha n}$ for an exponent outside
$$
 \alpha=d-\sum_{i=1}^m\frac1{d_i},
 \qquad d_i\in\mathbb Z_{>0},\qquad \sum_i d_i\le d .                      \tag{1}
$$
We give a positive answer for $d=4$ by a class with exponent $10/3$ defined by five forbidden patterns of length two. We also obtain an exponential growth constant after removing the factorial power for these examples. Their separate question on p. 19 about avoiding one pattern remains outside the scope of this argument.

## Statement

Put $D=d+1$ and let $3\le r\le D-2$ be integral. See the [priority discussion](PRIORITY.md) for the adjacent antichain question, excluded here. Write $\pi_0=\mathrm{id}$ and let $A_n$ count $d$-tuples $(\pi_1,\ldots,\pi_d)$ of permutations of $[n]$ such that for each $i<j$ the signs of
$$
 \pi_0(j)-\pi_0(i),\ \ldots,\ \pi_d(j)-\pi_d(i)
$$
change at most $r-1$ times. Restricting to a common subset of positions and standardizing each permutation preserves this property.

**Theorem.** For a constant $c_{D,r}\in(0,\infty)$,
$$
 A_n=(n!)^{D-D/r}(c_{D,r}+o(1))^n .                                    \tag{2}
$$

For every odd $r\ge3$ take $d=r+1$. The deficit from $d$ is then $2/r$. A single reciprocal cannot give it, and two or more reciprocals in (1) sum to at least $4/(r+1)>2/r$ by Cauchy–Schwarz. For $D=5,r=3$ the forbidden patterns are
$$
1010,\quad 1011,\quad 1001,\quad 1101,\quad 0101,
$$
where a bit $1$ denotes $21$ and a bit $0$ denotes $12$ in the corresponding permutation. Indeed, prepend a $0$ for the identity and retain precisely the five bit strings with at least three changes. Stirling's formula converts (2) to $n^{(10/3)n}$ times an exponential factor in this case.

A [small check](check.py) compares both descriptions through size four. The proof of the new factorial exponents ends at §2. The remaining sections show that the exponential constants exist.

## 1. Two geometric facts

Let $C$ be the closed cone in $\mathbb R^D$ of vectors having at most $r-1$ sign changes after deleting zero coordinates. It is the union of the closed orthants of sign patterns with this property. Let $E$ be the $r$-dimensional subspace of evaluations of polynomials of degree at most $r-1$ at $1,\ldots,D$, and let $P$ denote orthogonal projection onto $E$.

First, $E\setminus\{0\}\subset\operatorname{int} C$ and $E^\perp\cap C=\{0\}$. Indeed a nonzero polynomial has at most $r-1$ zero evaluations and its other signs change at most $r-1$ times by the intermediate value theorem. Any assignments of signs at those zeros are attainable by arbitrarily small polynomial perturbations by interpolation. Conversely for any nonzero $v\in C$ make a polynomial with simple roots strictly between successive nonzero entries of opposite sign, one per change, with no other roots. Choose the overall sign to agree with the first nonzero entry. Its evaluation vector has strictly positive scalar product with $v$. Compactness therefore gives
$$
 |v|\le K |Pv|\qquad(v\in C).                                          \tag{3}
$$

Second, there are invertible linear maps $T$ arbitrarily close to the identity satisfying
$$
 T(C\setminus\{0\})\subset\operatorname{int} C.                          \tag{4}
$$
Take $T_{ij}=\exp(-a(i-j)^2)$ for $a$ large. Ignoring positive row factors, $Tv$ is the evaluation of
$$
 Q(z)=\sum_{j=1}^D v_j e^{-aj^2}z^j
$$
at $z=e^{2ai}$, $1\le i\le D$. By Descartes' rule $Q$ has at most $r-1$ positive roots and at most $k-1$ if $v$ has $k$ nonzero entries. Thus the nonzero evaluations have at most $r-1$ sign changes. If $l$ evaluations vanish, $l<k$, and the linear map from the $k$ coefficients in the support onto those $l$ values is surjective. Indeed any $l$ of these monomials give an invertible evaluation matrix by Descartes again. Arbitrarily small perturbations within this support can therefore give the zero evaluations any desired signs, without changing the others or the coefficient signs. Each such completion has at most $r-1$ changes. This proves (4).

## 2. Volume to exponential precision

Take $n$ labeled independent uniform points in $[0,1]^D$. Their relative orders after sorting by the first coordinate yield $d$ independent uniform permutations. Thus the volume $p_n$ of configurations whose pair differences all lie in $C$ is $A_n/(n!)^d$. Put $\beta=(D-r)/r$. We show
$$
 e^{-O(n)}n^{-\beta n}\le p_n\le e^{O(n)}n^{-\beta n}.                 \tag{5}
$$

For a lower bound choose $n$ sites on a translate of $E$ in the middle half of the cube with mutual distances at least $c n^{-1/r}$, by a grid in a fixed ball. By the interior property and compactness on the unit sphere in $E$, any choice of one point per site in balls of sufficiently small constant times $n^{-1/r}$ gives an admissible configuration. The $n!$ label assignments are disjoint, giving the lower bound.

For the upper bound we prove more generally that for measurable $U\subseteq E$, the volume of admissible configurations with all projections in $U$ is at most
$$
 (C_0 |U|)^n n^{-\beta n},                                             \tag{6}
$$
where $|U|$ is $r$-volume and constants can depend on $D,r$. By (3) the points lie on the graph of a uniformly Lipschitz map from their projections to $E^\perp$. Extend it coordinate by coordinate to a fixed box in $E$ containing the projected cube in its interior, using Lipschitz extension for real functions. The extended map is bounded and Lipschitz with fixed constants. On a regular grid of mesh comparable to $n^{-1/r}$ record its values rounded to that mesh. The number of records is at most $\exp(O(n))$. The first vertex costs a polynomial, and each next vertex in a spanning tree traversal has only a bounded number of choices. For each record and each projected point the possible fiber coordinates lie in a ball of radius $O(n^{-1/r})$. Fubini gives (6) after summing over records. This proves (5), and already answers the question on factorial exponents.

## 3. Extracting a limiting graph

Set $b_n=p_n^{1/n}n^\beta$ and $b=\limsup b_n\in(0,\infty)$. Along a subsequence realizing this limsup there are a compact nonempty set $F$ in the cube with $F-F\subset C$ and families of admissible configurations of volume at least
$$
 n^{-\beta n}(b-o(1))^n                                                 \tag{7}
$$
all within Hausdorff distance $o(1)$ of $F$. Indeed, cover the hyperspace of nonempty compact subsets of the cube by finite nets at radii decreasing to zero sufficiently slowly that their sizes are $e^{o(n)}$. Keep a largest volume family in one ball and take a converging subsequence of its centers by Hausdorff compactness. The assertion follows by closedness of $C$.

We may discard an arbitrarily small part of the projected graph in the following sense. If $V\subset E$ is closed with $|V\cap PF|$ sufficiently small, requiring every projected point to lie outside $V$ still permits, for some arbitrarily large $m$, admissible families of volume
$$
 p'_m\ge m^{-\beta m}(b-\epsilon)^m                                      \tag{8}
$$
arbitrarily close pointwise to $F$. Here $0<\epsilon<b$ is fixed, and the conclusion only requires each point to be close to some element of $F$.

To check this, choose $\eta>0$. By closedness and boundedness, for large $n$ the projections of the discarded points in (7) are in a subset of $V$ of volume at most $|V\cap PF|+o(1)$, by intersecting with shrinking closed neighborhoods of $PF$. For $j$ discarded labels, bound their volume by (6) and ignore all cross restrictions. If (8) fails for all sufficiently large $m$ at some prescribed positive tolerance, bound the remaining volume by $m^{-\beta m}(b-\epsilon)^m$, $m=n-j$, times a fixed constant for small $m$. Put $a=C_0(|V\cap PF|+\eta)$ and $p=1+\beta$. After multiplication by $n^{\beta n}$ the resulting upper bound is at most a constant times
$$
 \sum_{j=0}^n \binom nj \frac{n^{\beta n}}{j^{\beta j}m^{\beta m}} a^j(b-\epsilon)^m
 \le (n+1)\left(a^{1/p}+(b-\epsilon)^{1/p}\right)^{pn}.
$$
Use $0^0=1$, the entropy bound $\binom nj\le n^n/(j^j m^m)$, and maximize each term. For small enough $|V\cap PF|$ and $\eta$ this contradicts (7), proving (8).

## 4. Replication of nearly affine pieces

Fix a small $\epsilon>0$. Choose $T$ from (4) close enough to the identity, and $s<1$ sufficiently close to one, so
$$
 H(z)=\tfrac12\mathbf1+sT(z-\tfrac12\mathbf1)
$$
maps an open neighborhood of the cube inside the cube, with $|\det(sT)|>1-\epsilon$. By compactness, there is $\xi>0$ such that any vector $w$ within $\xi|v|$ of a nonzero $v\in C$ satisfies $Tw\in C$. We use $H$ only at the very end.

By (3), $F$ is the graph over $U=PF$ of a Lipschitz function $f$ taking values in $E^\perp$. Again extend $f$ to the fixed box. Write $g(x)=x+f(x)$. At almost every $x\in U$, $x$ is a density point of $U$ and $f$ is differentiable. At such a point the linear map $Dg(x)$ has image in $C$. Indeed for fixed $v\in E$, density provides $x_t\in U$ at distance $o(t)$ from $x+tv$ as $t\downarrow0$. Use $(g(x_t)-g(x))/t\in C$ and closedness.

Fix $0<\sigma<\epsilon$ and choose $\delta>0$ sufficiently small compared with $\sigma,\xi$ and the neighborhood in the definition of $H$, independently of the sample size and replication count below. Subdivide the box in $E$ into equal cubes $Q$ of sufficiently small fixed side $\rho$. Select those meeting a compact set of good points in $U$ chosen as follows. For each selected cube, some good point $x_Q\in Q\cap U$ supplies the affine map $L_Q(y)=g(x_Q)+Dg(x_Q)(y-x_Q)$ satisfying
$$
 \sup_{y\in Q}|g(y)-L_Q(y)|\le\delta\rho,\qquad
 \sup_{y\in Q}\operatorname{dist}(L_Q(y),F)\le\delta\rho .              \tag{9}
$$
Here $\delta>0$ can be arbitrarily small. Indeed differentiability gives the first estimate for all sufficiently small scales at each good point. Density gives $\sup_{y\in Q}\operatorname{dist}(y,U)=o(\rho)$, which yields the second via the Lipschitz bound, starting with smaller tolerances. The set of points for which these estimates hold for all sufficiently small radii about them has full measure in $U$. Restrict to a common sufficiently small radius threshold and then a compact subset losing arbitrarily little volume by inner regularity. Take every closed cube meeting this compact subset. The complement $V$ of the interior of their union is closed and $|V\cap U|$ can be made as small as needed for (8).

Take a large $m$ and a family as in (8) with tolerance sufficiently small relative to $\delta\rho$. Ignore points on subdivision boundaries, a null set. Every member point $z$ with projection $x\in Q$ then satisfies
$$
 |z-L_Q(x)|\le2\delta\rho,                                             \tag{10}
$$
using the Lipschitz bound on $g$ and proximity to $F$.

For an integer $k\ge1$, shrink each selected cube about its center by $1-\sigma$, subdivide the shrunken cube into $k^r$ equal cubes, then shrink each again about its center by $1-\sigma$. Label the final subcubes $1,\ldots,k^r$ in each $Q$. For each label $j$ take an independent copy of the entire $m$-point family. A point $z$ of this copy with projection in $Q$ is sent, before applying $H$, to
$$
 z'=L_Q(c_j)+\lambda (z-L_Q(c)),\qquad \lambda=(1-\sigma)^2/k ,
$$
where $c$ is the center of $Q$ and $c_j$ that of its $j$th final subcube. Its projection $x'$ lies in that subcube since $PL_Q$ is the identity. By (10), $|z'-L_Q(x')|\le2\lambda\delta\rho$, so the distance to $F$ is at most $3\delta\rho$.

We check admissibility of differences after applying $H$ in three cases.

* Within one final subcube, the original differences were in $C$ and have just been scaled before applying $H$.
* Between distinct final subcubes of one $Q$, the difference is within $4\lambda\delta\rho$ of a tangent vector in $C$ of length at least $\sigma(1-\sigma)\rho/k$ by projected separation.
* Between two different parents, the projected separation is at least $\sigma\rho$. The difference is within $6\delta\rho$ of a difference in $F-F$ of length at least $(\sigma-6\delta)\rho$.

Thus choosing $\delta$ sufficiently small makes the last two errors smaller than $\xi$ times the indicated lengths. All points stay inside the cube after applying $H$. This verifies the construction.

Write $J=k^r$, $N=Jm$ and $w=|\det(sT)|(1-\sigma)^{2D}$. Since the projected subcubes recover the copy label and the original parent after inverting $H$, the maps are injective and the different allocations of output labels are disjoint. Within each group of $m$ labels use their natural order. The piecewise affine change of variables yields
$$
 p_N\ge \frac{N!}{(m!)^J}(p'_m)^J (w k^{-D})^N .
$$
Stirling's formula and $r(1+\beta)=D$ give
$$
 \liminf_{k\to\infty} b_{m k^r}
 \ge w(b-\epsilon)\exp(-O(\log m/m)).
$$
For fixed $m$ the same lower bound holds for the full lower limit. Indeed $p_n$ decreases in $n$ by deleting points, and the next $N=mk^r\ge n$ satisfies $N/n-1=O_m(n^{-1/r})$, so the normalization loss in taking $n$th roots is $\exp(o(1))$. We may take $m$ arbitrarily large, then $\epsilon$ arbitrarily small, sending $w$ to one. This proves $b_n\to b$. In (2) the constant is $c_{D,r}=be^{-\beta}$.
