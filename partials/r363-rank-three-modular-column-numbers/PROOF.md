# The exact three-row Heller constant and eventual quasi-linearity of simple column counts

> **Research draft.** Not independently reviewed. No claim of priority or formal verification.

The [all-parameter Heller formula](HELLER-ALL.md) and its [finite certificate](verify-heller-finite.cpp) give $h(\Delta,3)=6\Delta+7$ except for $h(4,3)=33$. The [earlier eventual argument](HELLER.md) uses a separate [rational checker](verify-column-projections.py). The proof below covers both column counts, giving eventual quasi-linearity but no explicit coefficients for the simple count.

## Eventual quasi-linearity of the two rank-three column numbers

For an integer matrix of rank three with three rows, let $\Delta(A)$ be the largest absolute determinant of a three-column submatrix. With **exactly** $\Delta(A)=\Delta$ write $h(\Delta,3)$ for the maximum number of distinct columns, and $s(\Delta,3)$ for the maximum number of nonzero, pairwise nonparallel columns.

**Theorem.** Both $h(\Delta,3)$ and $s(\Delta,3)$ are eventually quasi-linear in $\Delta$. That is, for each function there is a positive integer $p$ and a rational affine formula on each residue class modulo $p$ valid for all sufficiently large positive integers $\Delta$ in that class.

This gives both functions at rank three in [Kriepke and Schymura, *On generic $\Delta$-modular integer matrices with two rows*, Question 1.2(ii), p. 5](https://arxiv.org/pdf/2502.15394#page=5); see their [definitions on p. 2](https://arxiv.org/pdf/2502.15394#page=2) and [journal version](https://doi.org/10.1137/25M1745878). Their two-row generic function is also the two-row simple one, but genericity and simplicity differ in rank three. More precisely, [their Theorem 1.1 and prior-work summary, p. 3](https://arxiv.org/pdf/2502.15394#page=3) give $s(\Delta,2)=\Delta+4$ on residue 2, $\Delta+3$ on odd residues, and $\Delta+2$ on residues 0 and 4 modulo 6, for $\Delta\ge10^8$; they credit Lee, Paat, Stallknecht and Xu for $h(\Delta,2)=4\Delta+3$ for all positive $\Delta$. We do not give the eventual periods or coefficients here, nor claim monotonicity or the result in higher rank.

The key is a uniform geometric restriction: up to an integral unimodular change of rows, every sufficiently large extremal matrix has **two bounded rows**. Once this is known, the determinant constraints are linear in the remaining row, and even the nonparallel condition can be treated by counting directions in finitely many vertical fibers.

## 1. Lower benchmarks and lattice normalization

The unrestricted lower benchmark below is the rank-three case of the general construction of [Lee, Paat, Stallknecht and Xu](https://doi.org/10.1287/moor.2022.1339); see [Averkov and Schymura, equation (2)](https://link.springer.com/article/10.1007/s10107-023-01964-2) for the stated bound. We spell out this specialization and use it in both settings.

For every $\Delta\ge1$ consider
$$
0,\qquad \pm(k,0,0)\ (1\le k\le\Delta),\qquad
\pm(k,1,0),\,\pm(k,0,1)\ (0\le k\le\Delta),\qquad \pm(0,1,-1).
$$
The largest determinant magnitude is $\Delta$: a nonzero determinant with a column on the first axis is its magnitude, and otherwise determinants are zero or signed differences of two parameters. Taking distinct directions as well gives the benchmarks
$$
h(\Delta,3)\ge6\Delta+7,\qquad s(\Delta,3)\ge2\Delta+4. \tag{1}
$$
In the simple case keep $(\Delta,0,0)$ as the first-axis representative to retain an exact witness.

Select an actual three-column basis $B$ of determinant magnitude $\Delta$. Work with the lattice $\Lambda=B^{-1}\mathbb Z^3$ of covolume $1/\Delta$, containing the three coordinate vectors. Let $K$ be the convex hull of the normalized columns $B^{-1}a$ and their negatives. By Cramer's rule, $K\subseteq[-1,1]^3$, and multilinearity gives
$$
|\det(u,v,w)|\le1\qquad(u,v,w\in K). \tag{2}
$$
The column count in the unrestricted case is at most $|\Lambda\cap K|$, and in the simple case at most half the number of primitive lattice points in $K$: each nonzero direction represented contains both primitive signs by convexity. In particular these maxima exist for fixed $\Delta$, since $\Lambda\subseteq\Delta^{-1}\mathbb Z^3$.

Write $\ell_1\le\ell_2\le\ell_3$ for the Euclidean successive minima of $\Lambda$, all at most one. We have $\ell_1\to0$ as $\Delta\to\infty$; for example, the $\Delta$ cosets modulo $\mathbb Z^3$ give that many points of the unit half-open cube and two are close by subdivision.

We use a simple uniform counting observation in dimensions two and three. If a lattice of covolume $\lambda$ contains independent vectors of lengths at most $\delta\to0$ in the full dimension, then in any one of its translates the number of points of a uniformly bounded convex set $F$ is at most
$$
(\operatorname{vol}(F)+o(1))/\lambda .
$$
Indeed, the short vectors generate a sublattice with fundamental-cell diameter $O(\delta)$. Count using translates of this cell in each coset, then sum over the index. Enlargement by a coordinate box of radius $O(\delta)$ costs $o(1)$ in volume uniformly: add its coordinate segments one at a time, each increasing the volume by at most its length times the corresponding projection volume. The observation applies also to any fixed integer multiple of the lattice.

## 2. Symmetrization under the determinant constraint

Any centrally symmetric convex body $K$ in three dimensions satisfying (2) has volume at most $4\pi/3$. We give the argument in a form also controlling parallel slices.

A Steiner symmetrization centered on a hyperplane through zero preserves volume and (2). For the latter, fix the orthogonal projections of three columns onto the hyperplane. Their determinant is a linear form in their three heights. Its maximum absolute value over the three corresponding intervals is the absolute contribution of the interval centers plus the sum of absolute coefficients times the half-lengths. Centering therefore cannot increase that maximum. The operation retains central symmetry and a common containing ball centered at zero. If the symmetrizing direction is horizontal, each horizontal slice area is preserved as well by integration of chord lengths.

For precision, in a fixed containing ball minimize the integral of $\|x\|^2$ over centrally symmetric convex bodies satisfying (2) and having at least the original volume. Such a minimizer exists by compactness of bounded closed convex sets in the Hausdorff metric and continuity of volume and of this integral. One may also require areas at any fixed finite list of horizontal levels to be **at least** their original values, by upper semicontinuity of slice area: limit points of a sequence of points in a fixed level belong to that same slice of the limit body. Symmetrizing strictly decreases the integral unless the body is already symmetric in the chosen hyperplane: along each positive-length chord the decrease is its length times the square of the old midpoint's displacement from the hyperplane. Equality almost everywhere gives equality of the convex bodies, since their interiors determine them.

Without slice constraints all the hyperplanes are permitted, so the minimizing body is a ball, of radius at most one by (2). This proves the volume bound. With slice constraints, vertical hyperplanes are permitted, giving a body of revolution about the vertical axis. Thus it suffices to bound the relevant slice areas by the areas $\pi r(y)^2$ of centered disks. The radius function $r$ is even, concave on the interval of nonempty slices, and nonincreasing on the positive half by convexity and symmetry. If endpoint slices of the original body are singletons we can also require the centered endpoints at those levels in the comparison body: an originally nonempty level remains nonempty under horizontal-direction symmetrization, and nonemptiness at fixed height is closed. We impose this when using such levels.

## 3. Two or three small lattice directions cannot attain the benchmarks

Suppose along a sequence $\Delta\to\infty$ we have $\ell_2\to0$. First, if also $\ell_3\to0$, the counting observation and volume bound give
$$
h\text{-case count}/\Delta\le4\pi/3+o(1)<6 .
$$
In the simple case count only the seven nonzero congruence classes modulo $2\Lambda$ and divide by two. This gives
$$
s\text{-case count}/\Delta\le (7/16)(4\pi/3)+o(1)<2 .
$$
Both estimates are incompatible with (1).

We may therefore pass to a subsequence with $\ell_3$ bounded below. Take the plane spanned by the first two independent short lattice vectors. Orthogonal projection to its normal line gives a one-dimensional lattice of spacing $a$, since the plane is lattice-rational. We have $a\le1$ by the coordinate vectors, and $a$ is bounded below: a lattice lift of the spacing can have its horizontal component reduced to $O(\ell_2)$ using the two short vectors, so $a\to0$ would force $\ell_3\to0$. In coordinates with this plane horizontal, multiply horizontal coordinates by $\sqrt a$ and the vertical one by $1/a$. This preserves volume and determinants, keeps the bodies uniformly bounded, and makes the lattice heights exactly $\mathbb Z$. The horizontal lattice has covolume $1/\Delta$ and two independent vectors of lengths tending to zero.

After extraction assume the highest occupied column level in absolute value is a fixed integer $m\ge1$. This is also the extreme height of the symmetrically completed convex body. Write $\pi t_k=\pi r(k)^2$ for the area of level $k$ in the comparison body of revolution from §2, $-m\le k\le m$. These dominate the original slice areas. Then
$$
\begin{aligned}
h\text{-case count}/\Delta &\le \pi T+o(1),\qquad T=t_0+2\sum_{k=1}^m t_k,\\
s\text{-case count}/\Delta &\le \frac{\pi}2 S+o(1),\qquad
 S=\gamma_0 t_0+2\sum_{k=1}^m\gamma_k t_k,\qquad
 \gamma_k=\prod_{\substack{p\in\{2,3,5\}\\p\mid k}} (1-p^{-2}).
\end{aligned} \tag{3}
$$
Indeed, each level is a translate of the horizontal lattice. Use a basis of that lattice together with a lift of height one as a basis of the full lattice. At level $k$ a primitive vector cannot have both horizontal integer coefficients divisible by any of $2,3,5$ dividing $k$. Counting the remaining residue classes modulo 30 by the uniform observation gives (3), with $\gamma_0=16/25$.

### 3.1. Area bounds

The determinant constraint (2) gives
$$
t_0\le1/m,\qquad t_k\le\frac{2}{3\sqrt3\,k}\quad(1\le k\le m),\qquad
4m^2 t_0t_m\le1. \tag{4}
$$
For the first inequality use two perpendicular radius vectors at zero and the center at height $m$. For the second use a regular triangle at height $k$. For the third use two opposite horizontal offsets of length $r(m)$ at height $m$ and a perpendicular radius at zero. Also, for $1\le k<m$,
$$
m t_k+\sqrt2\, k\sqrt{t_k t_m}\le1. \tag{5}
$$
Take offsets $(r(k),0),(0,r(k))$ at $k$ and $(-r(m)/\sqrt2,-r(m)/\sqrt2)$ at $m$.

Between successive integer levels, concavity puts $r$ above the linear interpolant. Integrate its square on both sides of zero and use the volume bound:
$$
T\le\frac43+t_m+\frac13\sum_{k=1}^m(r(k-1)-r(k))^2
\le\frac43+\frac{7}{16m}. \tag{6}
$$
For the last inequality bound the sum of squares by $(r(0)-r(m))^2$ by monotonicity. With $u=\sqrt m\,r(m)$ use (4) and $u^2+(1-u)^2/3<7/16$ for $0\le u\le\sqrt{2/(3\sqrt3)}$, by convexity and checking the endpoints. This already gives $\pi T<6$.

### 3.2. The primitive count

We check $S<14/11<4/\pi$ with a uniform strict gap. By symmetry and monotonicity the sum of $t_k$ over the even indices in $[-m,m]$ is at least $(T-t_0)/2$: on the nonnegative side pair each odd index with the preceding even one. Since even coefficients are at most $3/4$, with $\gamma_0=16/25$,
$$
S\le\frac78 T+\frac{3}{200} t_0.
$$
This suffices for $m\ge4$ by (4) and (6). For the small heights the following decimal bounds are exact rational estimates; use $2/(3\sqrt3)<0.385$.

* $m=1$. Here $S=0.64t_0+2t_1$. For $t_1\le0.25$ this is at most $1.14$. Otherwise $S\le0.16/t_1+2t_1$ by (4), below $1.19$ by checking the endpoints $0.25,0.385$ of the convex upper bound.
* $m=2$. Here $S=0.64t_0+2t_1+1.5t_2$. For $t_2\le0.12$ it is at most $0.32+0.77+0.18=1.27$. Otherwise (5) gives $t_1<0.36$, so $S\le0.04/t_2+0.72+1.5t_2<1.24$ by checking the endpoints $0.12,0.1925$.
* $m=3$. Here $S=0.64t_0+2t_1+1.5t_2+(16/9)t_3$. For $t_3\le0.055$ use $t_1\le t_0\le1/3$, $t_2<0.1925$, obtaining $S<1.27$. For $0.055<t_3\le0.11$ use (5) with $k=1$ to get $t_1<0.28$, again giving $S<1.27$. Finally if $t_3>0.11$, (4) gives $t_1\le t_0<0.253$, so $S<1.19$ using $t_3<0.385/3$.

This contradicts both benchmarks and finishes the exclusion of $\ell_2\to0$.


## 4. A bounded two-row normal form

We have proved the existence of an absolute $c>0$ such that $\ell_2\ge c$ whenever $\Delta$ is sufficiently large and the count attains the corresponding lower benchmark (1) or better. Indeed, otherwise a sequence with $\ell_2\to0$ contradicts §3. This argument uses neither lattice saturation of the matrix columns nor primitivity of its exact determinant witness.

Take a shortest nonzero lattice vector $v$, necessarily primitive in $\Lambda$. Project orthogonally to $v^\perp$. The image is a two-dimensional lattice: extend $v$ to a basis of $\Lambda$ and project the other two basis vectors. Any nonzero projected vector has length at least
$$
\sqrt{\ell_2^2-\ell_1^2/4}
$$
by lifting it and reducing the lift along $v$ to within $\ell_1/2$ of the perpendicular plane. The reduced lift and $v$ are independent, and the lift has length at least $\ell_2$. Thus the projected lattice has shortest length uniformly bounded below. It contains two independent projections of coordinate vectors of lengths at most one.

Choose a shortest nonzero vector $b_1$ of this lattice and extend it to a basis $b_1,b_2$, reducing $b_2$ along $b_1$. Its component perpendicular to $b_1$ has magnitude at most one since that component generates the one-dimensional perpendicular projection, which contains a nonzero vector of length at most one. That magnitude is at least $\sqrt3\,\|b_1\|/2$ by reduction and minimality of $\|b_1\|$. So this basis and its inverse are uniformly bounded in norm, since $\|b_1\|\le1$.

Lifts of $b_1,b_2$ together with $v$ form a basis of $\Lambda$. Coordinates of normalized columns in this basis are obtained from the original integer columns by an integral unimodular row transformation, since $B$ maps the new basis to a basis of $\mathbb Z^3$. Their first two coordinates are the coordinates in $b_1,b_2$ of vectors of norm at most $\sqrt3$. Consequently, for an absolute integer $J$, every such matrix can be put in the form
$$
(p,z),\qquad p\in[-J,J]^2\cap\mathbb Z^2,\quad z\in\mathbb Z. \tag{7}
$$
No bound on $z$ is required.

## 5. Finite systems and the maximum

Fix one of the finitely many sets of occupied projections $p$ in (7). For each $p$ let $[l_p,u_p]$ be an interval with integer endpoints $l_p\le u_p$. Form the completion containing all integer heights in each interval. Require the determinants of all triples of endpoints to be between $-\Delta$ and $\Delta$, and one to equal $\Delta$ or $-\Delta$, with $\Delta\ge1$. These are finitely many linear integer constraints and choices of witness: determinants are linear in the heights because the horizontal coordinates are fixed. Triples may use a fiber more than once; repeated identical columns have zero determinant. Multilinearity, or linear interpolation in each height, gives the bound for all triples in the completion.

Conversely, an original matrix form (7) gives these intervals by taking the extreme heights, which occur among the columns. Some endpoint triple still attains $\Delta$ in absolute value, since the original witness is an interpolation of endpoint triples. The unrestricted completion therefore preserves exact $\Delta$ and has count
$$
N=\sum_p(u_p-l_p+1).
$$
For the simple problem let $N$ be the number of distinct unoriented nonzero directions in the completion. This count can also be attained with **exact** $\Delta$: first retain a witness endpoint triple (independent, hence with three distinct directions), then one representative of each other direction. No replacement by primitive representatives is needed.

In the latter case the function $N$ is given by finitely many linear integer systems with auxiliary variables. To see this, the fiber $p=0$, if present, contributes one precisely when it contains a nonzero height. Order the other projections. Within a fixed nonzero fiber different heights have different directions. Its height $z$ has appeared earlier only if some earlier $q=\alpha p$ for a fixed rational $\alpha\ne0$ has
$$
\alpha z\in\mathbb Z,\qquad l_q\le\alpha z\le u_q .
$$
Use inclusion-exclusion over these tests within $l_p\le z\le u_p$. Each intersection restricts $z$ to multiples of a fixed positive integer and to finitely many lower and upper bounds which are rational linear expressions in the endpoints. After dividing by that fixed integer to count multiples, round up the lower bounds and down the upper bounds; each such rounding is specified by two linear integer inequalities after clearing denominators. Choose the active maximum lower and minimum upper bounds and test emptiness, another finite split into linear constraints. Thus every intersection count and their signed sum have the claimed description.

Consequently, for either function, the set of attainable completed pairs $(\Delta,N)$ is a finite union of projections of systems $Ax=b$ on nonnegative integral variables, including $\Delta,N$ as coordinates (introduce slacks and split unrestricted variables). Its maximum $N$ at each sufficiently large $\Delta$ is exactly the desired one by §§1–4 and the completion argument.

For completeness, each such system projects to a finite union of translates of finitely generated additive monoids in $\mathbb Z_{\ge0}^2$. The set of coordinatewise minimal solutions is finite by Dickson's lemma, as is the set of minimal nonzero nonnegative solutions of $Ax=0$. Every solution dominates a minimal solution; their difference is a sum of the latter homogeneous generators by induction on the sum of its coordinates. Projection preserves this form.

In a nonempty translated monoid no generator can have zero first coordinate and positive second coordinate by finiteness of the maximum at fixed $\Delta$. Discard zero generators and ignore singleton components for eventual assertions. Choose a generator $(d,c)$ of maximal slope $c/d$. In maximizing at fixed $\Delta$, each other generator $(d',c')$ may be used fewer than $d$ times: replace $d$ copies by $d'$ copies of $(d,c)$ without loss. Thus for each of finitely many bounded choices the best second coordinate is affine in $\Delta$ on a single arithmetic progression, starting from some threshold. Passing to a common modulus, each residue class eventually has a maximum among finitely many affine functions, eventually a single affine function. There are no missing residue classes by the benchmarks and the normal form. This proves the theorem.
