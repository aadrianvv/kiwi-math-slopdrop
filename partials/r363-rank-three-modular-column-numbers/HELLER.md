# The exact eventual Heller constant in rank three

> **Research draft.** Not independently reviewed. No claim of priority or formal verification.

**Theorem.** For every integer $\Delta\ge 2000$,
$$
\boxed{h(\Delta,3)=6\Delta+7.}
$$
Here $h(\Delta,3)$ is the maximum number of distinct integer columns of a three-row matrix having maximum absolute three-column determinant **exactly** $\Delta$. Zero and both signs are allowed. The same formula holds in this range with maximum **at most** $\Delta$ and full row rank, by the proof below.

This answers the three-row case of [Averkov–Schymura, arXiv:2111.06294, Question 6.5](https://arxiv.org/pdf/2111.06294#page=25), [published Question 5](https://doi.org/10.1007/s10107-023-01964-2), affirmatively. Their unrestricted all-parameter predecessor conjecture from Lee–Paat–Stallknecht–Xu fails already at $h(4,3)=33$. We do **not** assert here that $4$ is the only exceptional value, nor give a threshold in higher rank. We also obtain eventual monotonicity and polynomiality in the three-row unrestricted case of [Kriepke–Schymura, Question 1.2](https://arxiv.org/pdf/2502.15394#page=5).

The [all-parameter companion](HELLER-ALL.md) handles the remaining range separately.

The lower bound is the [Lee–Paat–Stallknecht–Xu construction](https://arxiv.org/pdf/2105.08160), in the difference-set form explained by [Averkov–Schymura, p. 3](https://arxiv.org/pdf/2111.06294#page=3): take the differences of two elements of $\{0,e_1,2e_1,\ldots,\Delta e_1,e_2,e_3\}$. This gives the zero column, $\pm k e_1$ for $1\le k\le\Delta$, $\pm(e_i-k e_1)$ for $i=2,3$ and $0\le k\le\Delta$, and $\pm(e_2-e_3)$. Apart from sign the nonzero determinants are parameters or differences of parameters, and $(\Delta e_1,e_2,e_3)$ witnesses equality.

## 1. A primitive axis with a small planar determinant

Assume a full-rank set of at least $6\Delta+8$ columns with all absolute determinants at most $\Delta$. Write $C$ for the convex hull of these columns and their negatives. The bound holds throughout $C$ by multilinearity. Since $6\Delta+8>22^3$, two columns have the same residue modulo 22. Their half-difference belongs to $C$, so $11v\in C$ for some primitive integer vector $v$: divide the nonzero difference by 22 and take the primitive vector in that direction, using $0\in C$.

Make a unimodular change of coordinates taking $v$ to the last coordinate vector. Let $P$ denote the projection of $C$ onto the first two coordinates, a centrally symmetric lattice polygon. Denote by $d$ the maximum of $[p,q]=|\det(p,q)|$ for $p,q\in P$. It is attained at vertices, and
$$
1\le d\le\Delta/11, \tag{1}
$$
using $11v$ as the third column.

Now divide the last coordinate by $\Delta$, writing $K$ for the resulting body. Thus every absolute determinant of three vectors in $K$ is at most one. For each $p\in P$, let $w(p)$ be the real length of its vertical fiber in $K$. This is an even concave function on $P$. Write
$$
H=\sum_{p\in P\cap\mathbb Z^2} w(p).
$$
Each original fiber contains at most $\Delta w(p)+1$ integer points. The rank-two theorem $h(d,2)=4d+3$ of [Lee–Paat–Stallknecht–Xu, in their convention $c(d,2)=2d+1$ up to sign and omitting zero](https://arxiv.org/pdf/2105.08160#page=21) applies to all lattice points of the projection. Thus the original count satisfies
$$
N\le \Delta H+4d+3. \tag{2}
$$

For any $p,q,r\in P$, allowing repeated projections, the determinant bound implies
$$
[q,r]w(p)+[r,p]w(q)+[p,q]w(r)\le2. \tag{3}
$$
Indeed, the determinant is a linear form in three independently chosen fiber heights, whose range has length equal to the left side. In particular,
$$
w(p)\le w(0)\le 2/d,\qquad
w(p)\le \frac{1}{\max_{q\in P}[p,q]}\quad(p\ne0), \tag{4}
$$
by concavity and (3), first with zero and a maximizing pair, then with $p$ twice.

## 2. Small projected determinants

If $d=1$, choose representatives of the nonzero projected lattice points modulo sign. There are at most three by the planar bound. When there are at most two, (4) gives $H\le2+2(1+1)=6$. Otherwise each of the three pairwise determinants has magnitude one (along any line through zero there is at most one pair by (4)'s determinant normalization, since a nonprimitive point and any independent lattice point would give magnitude at least two). Then (3) bounds the sum of the three lengths by two and again $H\le6$. Hence $N\le6\Delta+7$ by (2).

**Finite projection lemma.** For $2\le d\le14$ one has $H\le215/36=6-1/36$.

Here is the finite proof, with complete exact-arithmetic replay in `verify-column-projections.py`. Only planar integer points and rational inequalities are needed; in particular this is not numerical LP evidence.

1. Choose a pair attaining $d$. By an integral unimodular transformation and sign choices write it as $(h,0),(a,k)$ with $h,k>0$, $hk=d$, $0\le a\le\lfloor k/2\rfloor$. Indeed send the first to its positive content times $e_1$, adjust the sign of the second, and shear the first coordinate modulo $k$; reflection of the first coordinate and changing the sign of the first vector permits the half-residue range.
2. Keep one representative $(x,y)$ from each nonzero pair, with $y>0$ or $y=0,x>0$. Every possible point satisfies $0\le y\le k$ and $|kx-ay|\le d$, by pairing it with the two fixed vectors. Hence $|x|\le h+a\le d$ since $h+k-1\le hk$. Start with **all** representatives satisfying these constraints.
3. Recursively delete a pair of opposite vertices of the current symmetric convex hull, other than the two fixed pairs. Test each visited set whose vertex determinants are all at most $d$. This reaches every target $P\cap\mathbb Z^2$ up to sign and zero: while some current point lies outside $P$, a vertex does, and removing that pair preserves all target points. For a finite planar set with nonempty interior its hull is determined by the vertices. The replay uses the ordinary lower and upper monotone chains (discard the middle point on every non-left turn in lexicographic scan and its reverse). Repeated visits to an identical set are skipped.
4. For each test let $S$ be its representatives and $b_p=\min(2/d,1/\max_{q\in S}[p,q])$. Start with $H/2\le 1/d+\sum_{p\in S} b_p$. If this is not below three, try up to two triples of distinct representatives, allowing the same triple twice. Give each a multiplier in $\{1/2,1/3,1/4\}$. If the sum of these selected multiples of (3) has coefficients $c_p$ on the left and right side $2L$, the certified bound is
$$
H/2\le 1/d+2L+\sum_{p\in S}\max(0,1-c_p)b_p .
$$
This follows by paying any remaining positive coefficients from (4) and using nonnegativity. The replay verifies that the first successful bound below three is always at most $215/72$.

The following are the replay's $d$, number of tested sets including coincidences across different normalizations, and largest certified half-bound.

```
2    15    35/12
3    24    215/72
4    67    215/72
5    58    179/60
6    197   59/20
7    112   1219/420
8    372   2423/840
9    305   7199/2520
10   660   7171/2520
11   332   78377/27720
12   1783  78167/27720
13   538   1011551/360360
14   1727  1009571/360360
```

Consequently $N\le(6-1/36)\Delta+59<6\Delta+7$ for $\Delta\ge2000$.

## 3. Large projected determinants

Suppose $d\ge15$. Take a primitive integral linear form on the projection plane minimizing $m=\max_{p\in P}|y(p)|$, and use it as coordinate $y$ in an integral unimodular coordinate pair $(x,y)$. A minimum exists and is a positive integer because $P$ has integral vertices and nonempty interior. At a vertex of height $m$, reduce its first coordinate $a$ by a shear so $|a|\le m/2$. For every $(x,y)\in P$, $|mx-ay|\le d$, hence $|x|\le d/m+m/2$. Minimality gives
$$
m^2\le2d. \tag{5}
$$
Write $A_j$ for the area of the section of $K$ by $y=j$, in the remaining real coordinates $(x,z)$. At fixed $j$, the sum of $w(x,j)$ over integral $x$ is at most $A_j+2/d$. In fact between any consecutive integral abscissae in the section the integral is at least the trapezoidal sum by concavity, leaving at most two half-endpoint terms, each bounded using (4). A singleton or empty integral range satisfies the same estimate. Therefore
$$
H\le\sum_{-m\le j\le m} A_j+\frac{4m+2}{d}. \tag{6}
$$

We recall the needed real slice estimate, also proved in the rank-three quasi-linearity argument:
$$
\sum_{-m\le j\le m} A_j\le\pi\left(\frac43+\frac{7}{16m}\right),
\qquad \sum_{j=-1}^{1} A_j\le 3\pi/2\quad\text{if }m=1. \tag{7}
$$
For a self-contained justification, Steiner symmetrization centered on a plane through zero preserves volume, central symmetry and the absolute determinant bound. After fixing projections the determinant is linear in three independent heights, whose range length is unchanged but whose interval of values becomes centered at zero. Symmetrization in a direction perpendicular to the $y$-axis also preserves all the listed section areas and their nonemptiness.

In a fixed centered containing ball, minimize the integral of the squared norm over centrally symmetric convex bodies satisfying this determinant bound, with at least the given volume, and with nonempty sections of at least the given areas at all indicated levels. Compactness in Hausdorff distance gives a minimizer: the volume and moment are continuous, and each fixed-level section area is upper semicontinuous since any limiting points belong to the same section of the limit body. Nonemptiness at fixed levels is closed. Permitted symmetrizations preserve the containing ball and strictly lower the moment unless the body is already symmetric about the relevant plane (the decrease along a chord is its length times the squared midpoint displacement; equality almost everywhere suffices since the interiors determine the convex bodies). Thus the minimizer is a body of revolution with centered disks of radii $r_j$ at the indicated levels. Dropping section requirements and applying the same minimization using all directions also gives a universal volume bound $4\pi/3$: the minimizer is then a ball of radius at most one by the determinant constraint.

The radius function is even and concave on its support, hence nonincreasing on $[0,m]$. We have
$$
r_0^2\le1/m,\qquad r_m^2\le \frac{2}{3\sqrt3\,m},\qquad 4m^2r_0^2r_m^2\le1 .
$$
For these bounds use, respectively, two perpendicular central radius vectors and the center at level $m$; a regular triangle at level $m$; and two opposite offsets at level $m$ together with a perpendicular radius at zero. Integrate the square of the linearly interpolated radii, bounded above by the actual squared radius function. The volume bound gives
$$
r_0^2+2\sum_{j=1}^m r_j^2
\le\frac43+r_m^2+\frac13\sum_{j=1}^m(r_{j-1}-r_j)^2
\le\frac43+\frac{7}{16m}.
$$
For the last step use monotonicity to bound the sum of squares by $(r_0-r_m)^2$ and check $u^2+(1-u)^2/3<7/16$ at the endpoints of $0\le u=\sqrt m\,r_m\le\sqrt{2/(3\sqrt3)}$, using convexity. For $m=1$, if $t=r_1^2\le1/4$ use $r_0^2\le1$; otherwise $r_0^2+2t\le1/(4t)+2t\le3/2$ by convexity on $[1/4,2/(3\sqrt3)]$. This proves (7).

## 4. Closing the inequalities

It suffices by (2) to have $H+4d/\Delta<6$. Use (5)–(7) and $\pi<22/7$.

* For $15\le d\le35$, first take $m=1$: $H\le3\pi/2+6/15<5.12$. For $2\le m\le5$, the bound in (6)–(7) is convex in real $m$, so check just 2 and 5. For $15\le d\le24$ this gives $H<5.94$, and $4d/\Delta\le0.048$; for $25\le d\le35$ it gives $H<5.35$, and $4d/\Delta\le0.07$. If $m\ge6$, use $(4m+2)/d\le 8/m+4/m^2$ from (5), giving $H<5.87$ and $4d/\Delta\le0.07$.
* For $d\ge36$, use $4d/\Delta\le4/11$ by (1). When $m\le3$, (7) gives the area sum below $4.89$ and $(4m+2)/d\le14/36$. When $m\ge4$, the area sum is below $4.54$, and $(4m+2)/d\le4\sqrt{2/d}+2/d<1$.

All cases contradict $N\ge6\Delta+8$, as required.
