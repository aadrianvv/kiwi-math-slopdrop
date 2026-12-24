# The sole exception to the three-row Heller formula

> **Research draft.** Not independently reviewed. No claim of priority or formal verification.

**Theorem.** For every positive integer $\Delta$,
$$
\boxed{h(\Delta,3)=6\Delta+7+2\,\mathbf 1_{\Delta=4}.}
$$
This is the maximum number of **distinct** columns of an integer matrix with three rows, of rank three, with largest absolute three-column determinant **exactly** $\Delta$. The formula is strictly increasing, so it also gives the answer for largest absolute determinant **at most** $\Delta$.

The exceptional value $h(4,3)=33$ and the small cases are known. We prove the formula for $\Delta\ge12$ and use [Averkov–Schymura, Table 1, p. 22](https://arxiv.org/pdf/2111.06294#page=22) for $1\le\Delta\le11$. This confirms their specific three-row prediction immediately before [Question 6.5](https://arxiv.org/pdf/2111.06294#page=25), [published Question 5](https://doi.org/10.1007/s10107-023-01964-2). It does not answer the question for every fixed number of rows. The result strengthens the earlier eventual three-row calculation.

The lower bound for $\Delta\ge12$ is the [Lee–Paat–Stallknecht–Xu construction](https://arxiv.org/pdf/2105.08160), in the difference-set form explained by [Averkov–Schymura, p. 3](https://arxiv.org/pdf/2111.06294#page=3): take the differences of two elements of $\{0,e_1,2e_1,\ldots,\Delta e_1,e_2,e_3\}$. This gives the zero column, $\pm k e_1$ for $1\le k\le\Delta$, $\pm(e_i-k e_1)$ for $i=2,3$ and $0\le k\le\Delta$, and $\pm(e_2-e_3)$. Apart from sign the nonzero determinants are parameters or differences of parameters, and $(\Delta e_1,e_2,e_3)$ witnesses equality.

## 1. The longest primitive radius

Write $T=\Delta\ge12$. Suppose the upper bound fails. Take the convex hull $C$ of the columns and their negatives. Every determinant of three vectors from $C$ has magnitude at most $T$ by multilinearity. We may count every point of $C\cap\mathbb Z^3$; their number $N$ is odd, so $N\ge6T+9$.

Let $\rho$ be the largest positive real such that $\rho v\in C$ for a nonzero integer vector $v$. It exists since $C$ is compact with zero in its interior, and only finitely many integer vectors can achieve a radius above any positive lower bound. The maximizing $v$ is primitive. Set
$$
q=\left\lfloor(6T+8)^{1/3}\right\rfloor .
$$
Two of the $N$ lattice points coincide modulo $q$, and their half-difference belongs to $C$ by symmetry and convexity. Hence $\rho\ge q/2$.

Send $v$ to the last coordinate vector by an integral unimodular transformation. The first two coordinates project $C$ to a centrally symmetric lattice polygon $P$. With $[p,r]=|\det(p,r)|$ put
$$
d=\max_{p,r\in P}[p,r].
$$
The maximum occurs at vertices. Using $\rho v$ as a third column gives $d\rho\le T$. There is another useful restriction. For any nonzero $p\in P\cap\mathbb Z^2$ put $g=\gcd(p_1,p_2)>0$. Lift $p$ to $(p,z)\in C$ with $z$ real. Then
$$
(p/g,\operatorname{round}(z/g))\in
\frac1g C+\frac1{2\rho}C
=\left(\frac1g+\frac1{2\rho}\right) C.
$$
This is a nonzero integer vector. By maximality of $\rho$ the scale factor is at least $1/\rho$, so $g\le2\rho$. We have proved
$$
d\ge1,\qquad
\max(q,G)\le 2\rho\le 2T/d,\qquad
G=\max_{0\ne p\in P\cap\mathbb Z^2}\gcd(p_1,p_2). \tag{1}
$$

Divide the last coordinate of $C$ by $T$ to obtain $K$. Write $w(p)$ for the real fiber length over $p\in P$ in $K$, and let $H=\sum_{p\in P\cap\mathbb Z^2} w(p)$. Then $w$ is even and concave. The determinants in $K$ have magnitude at most one. For three projections, including repetitions, the determinant varies over an interval of length at most two as the three real fiber heights vary independently. This gives
$$
[r,s]w(p)+[s,p]w(r)+[p,r]w(s)\le2. \tag{2}
$$
In particular
$$
w(0)\le2/d,\qquad
w(p)\le b_p:=\min\left(\frac2d,\frac1{M_p}\right),\quad
M_p=\max_{r\in P}[p,r],\quad p\ne0. \tag{3}
$$
Use (2) with zero and a maximizing pair, and with $p$ twice and a maximizer for $M_p$; also $w(p)\le w(0)$.

Let $S$ contain one representative of each nonzero pair $\{p,-p\}$ of projected lattice points, $n=|S|$. By [Lee–Paat–Stallknecht–Xu, $c(d,2)=2d+1$ up to sign and excluding zero](https://arxiv.org/pdf/2105.08160#page=21), $n\le2d+1$. Counting at most one plus length in each original fiber gives
$$
N\le TH+2n+1\le TH+4d+3. \tag{4}
$$
If $d=1$, all nonzero projections in $S$ are primitive since any independent lattice point gives a nonzero integral determinant of magnitude at most one. Hence the at most three representatives have all pairwise determinants of magnitude one. For $n=3$ use (2), and for $n=2$ use (3), to get $\sum_{p\in S}w(p)\le2$. Thus $H\le6$, contradicting (4).

## 2. Analytic exclusion of $d\ge37$

In this range $q\ge10$. Otherwise $1\le q\le9$ and
$$
(q+1)^3>6T+8\ge111q+8,
$$
by (1), impossible (check the endpoints by concavity of $111q+8-(q+1)^3$). Hence $d\le T/5$.

Choose a primitive integer linear form $y$ on the projection plane minimizing $m=\max_{p\in P}|y(p)|$, and complete it to unimodular coordinates $(x,y)$. The positive integer $m$ exists because the vertices are integral and $P$ has interior. We claim
$$
3m^2\le4d. \tag{5}
$$
Let $f(t)=\max_{(x,y)\in P}(x+t y)$. This convex function attains a minimum, which by the determinant bound is at most $d/m$: take any $(u,m)\in P$ and set $t=-u/m$. By shearing $x$ by an integer multiple of $y$ arrange for a minimizer $t_0\in[0,1]$. The choice of $m$ gives $f(0),f(1)\ge m$. If $f(t_0)\ge3m/4$ we are done. Otherwise maximizers at 0 and 1 have the respective forms $(x_1,-a),(x_2,b)$ with $0<a,b\le m$, $x_1\ge m$ and $x_2\ge m-b$. Thus
$$
f(t_0)\ge m-\min(t_0a,(1-t_0)b)\ge m-\frac{ab}{a+b}.
$$
It follows that $a+b>m$ since $ab/(a+b)\le(a+b)/4$. The determinant of the two maximizers is at least
$$
m(a+b)-ab\ \ge\ m(a+b)-(a+b)^2/4\ \ge\ 3m^2/4,
$$
as $m<a+b\le2m$. This proves (5).

Write $A_j$ for the area of the section of $K$ by $y=j$, in the remaining real coordinates $(x,z)$. At fixed $j$, the sum of $w(x,j)$ over integral $x$ is at most $A_j+2/d$. In fact between any consecutive integral abscissae in the section the integral is at least the trapezoidal sum by concavity, leaving at most two half-endpoint terms, each bounded using (3). A singleton or empty integral range satisfies the same estimate. Therefore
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

We now get $H<26/5$. For $m=1$ use $3\pi/2+6/37$, and for $2\le m\le7$ the upper estimate
$$
\pi\left(\frac43+\frac{7}{16m}\right)+\frac{4m+2}{37}
$$
is convex in $m$, so check only 2 and 7 (even $\pi<22/7$ suffices). For $m\ge8$, use $(4m+2)/d\le 16/(3m)+8/(3m^2)$ from (5) and check 8 by monotonicity. Therefore (4) gives $N< (26/5)T+4T/5+3=6T+3$, a contradiction.

## 3. Finite projection and determinant ranges

It remains to consider $2\le d\le36$. The accompanying exact-integer program `verify-heller-finite.cpp` proves this finite lemma, using only the constraints above and integer fiber counts. Here is the full enumeration and exclusion argument.

### 3.1. All projected polygons

Select a pair attaining $d$. By an integral unimodular transformation and sign choices it has the form $(h,0),(a,k)$ with $h,k>0$, $hk=d$, $0\le a\le\lfloor k/2\rfloor$. Indeed send the first to its positive content times $e_1$, adjust the sign of the second, and shear the first coordinate modulo $k$; reflection of the first coordinate and changing the sign of the first vector permits the half-residue range.

Keep as representatives $(x,y)$ those with $y>0$ or $y=0,x>0$. By pairing with the two fixed vectors every possible point satisfies $0\le y\le k$ and $|kx-ay|\le d$, hence $|x|\le h+a\le d$ since $h+k-1\le hk$. Start with all representatives satisfying these constraints. At every step take the hull of the current representatives and their negatives, and record its vertices modulo sign. The program finds one of the two opposite hull chains by the lexicographic scan deleting the middle point on every non-left turn; its negative gives the other chain, so the recorded opposite pairs suffice.

* If a pair of vertices has determinant magnitude larger than $d$, branch by deleting one or the other of these two vertex pairs. At least one must be absent in any target.
* Otherwise test the current set, then branch by deleting any one vertex pair.

Never delete a fixed pair. For a fixed normalization process an identical set only once. This reaches each target $S$: as long as a point lies outside $P$ a vertex does, and there is always a branch preserving all target points. If all remaining points are in $P$, a branch preserving the target has reached it. Determinant maxima are achieved on the hull vertices, so the program can use them to evaluate the $M_p$ as well.

### 3.2. A finite bound on $T$

For every tested $S$ we certify $H/2\le U<3$, initially using $U=1/d+\sum_{p\in S}b_p$. The code verifies strictness directly for $d\ge5$. For $d\le4$ if needed it verifies $U=29/10$ as an upper bound as follows: take zero, one or two inequalities (2) on distinct representatives, multiplied individually by $1/2,1/3$ or $1/4$. The same triple may be used twice. If their sum has coefficients $c_p$ on the left and right side $2L$, then
$$
H/2\le1/d+2L+\sum_{p\in S}\max(0,1-c_p)b_p.
$$
The program exhausts the indicated choices until it finds a right side at most $29/10$. This is an exact weighted sum of valid inequalities.

Now $6T+9\le N\le 2TU+2n+1$ requires
$$
(3-U)T\le n-4.
$$
Thus $n\le4$ is impossible. Otherwise we need only test
$$
\max(12,\lceil dG/2\rceil)\le T\le\left\lfloor\frac{n-4}{3-U}\right\rfloor,
\qquad(\lfloor 2T/d\rfloor+1)^3>6T+8, \tag{8}
$$
by (1). In particular no guessed finite cutoff on the original determinant is used.

### 3.3. Integer exclusions

For $p\in S$ write $n_p$ for the number of points of $C\cap\mathbb Z^3$ in its fiber and $l_p=\max(0,n_p-1)$. Then $l_p\le T w(p)$ even if the projected lattice point has no lattice lift in $C$. The central fiber has at most $2\lfloor T/d\rfloor+1$ points by (3). Thus any violation yields nonnegative integers satisfying
$$
\begin{aligned}
l_p&\le\lfloor T b_p\rfloor,\\
[r,s]l_p+[s,p]l_r+[p,r]l_s&\le2T\qquad(p,r,s\text{ distinct in }S),\\
\sum_{p\in S} l_p &\ge X+1,\qquad X=3T+3-\lfloor T/d\rfloor-n.
\end{aligned} \tag{9}
$$
Only necessity is needed. The program rules out (9) by the following decreasing recursion.

Start the integral upper bounds $u_p$ at $\lfloor T b_p\rfloor$. The total loss from them, $\sum_p(u_p-l_p)$, can be at most $s_0=\sum_p u_p-X-1$. If $s_0<0$ stop the branch. A triple whose left side at $u$ exceeds $2T$ by $E>0$, with largest coefficient $A$, forces a loss of at least $\lceil E/A\rceil$ on its three indices. Prune if this exceeds $s_0$, or if the sum of these lower bounds for any greedily chosen family of disjoint triples exceeds $s_0$. An initially satisfied triple can be ignored since bounds only decrease.

If not pruned, choose a violated triple maximizing $E/A$. The verifier aborts as a failure if none exists. At least one of its three terms must lose at least $E/3$. For each of its indices with positive coefficient $a$, recursively decrease that upper bound by $\lceil E/(3a)\rceil$, omitting the branch if this would make the bound negative. This covers all possibilities and strictly decreases the sum of bounds. Every tested instance is pruned.

### 3.4. Replay


```sh
g++ -std=c++17 -O3 verify-heller-finite.cpp -o verify-heller-finite
./verify-heller-finite
```

The arithmetic denominator $B=144403552893600$ is divisible by $1,\ldots,36$; the two-triple check uses a further factor 12. The verifier checks $n\le2d+1\le73$ and the upper bound on $T$ in (8) below $10000$. Thus $Tb_p B\le 9999 B$ and the scaled sums and products in the rational comparisons fit signed 64-bit arithmetic (the two-triple check has $n\le9$). Geometric coordinates have magnitude at most 36. The integer recursion has individual bounds below $10000$ and coefficients at most 36, so even products of total slack by a coefficient and the comparisons of $E/A$ by cross multiplication fit signed 32-bit arithmetic. No floating-point solver or feasibility oracle is used.

The four columns are $d$, tested projection sets including coincidences across normalizations, instances entering the recursion after the initial sum test, and recursive calls including root calls. The totals of the last three columns are $670822$, $11406$, and $42949$.


```
2 15 0 0
3 24 187 385
4 67 931 4990
5 58 2424 5102
6 197 2040 10181
7 112 582 1200
8 372 1838 8829
9 305 602 7930
10 660 896 1391
11 332 198 258
12 1783 1135 1660
13 538 97 97
14 1727 163 163
15 1947 52 52
16 3588 245 695
17 1241 0 0
18 6230 16 16
19 1920 0 0
20 9551 0 0
21 6657 0 0
22 8083 0 0
23 3896 0 0
24 27590 0 0
25 9706 0 0
26 15500 0 0
27 18141 0 0
28 37154 0 0
29 11033 0 0
30 68321 0 0
31 15510 0 0
32 67872 0 0
33 45785 0 0
34 50722 0 0
35 64433 0 0
36 189752 0 0
```

This excludes $N\ge6T+9$ for all remaining $d$ and proves the theorem.
