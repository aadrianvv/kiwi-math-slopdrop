# More than twice the side length in the no-four-on-a-circle problem

**Prior work and withdrawal from the estimates.** [Hara's November supplement](https://github.com/renomu/No-Four-on-a-Circle-Problem-in-the-Grid/blob/2181ef8a1fd85602f7910ef985945ee0d103ab62/JCTA_Supplementary_Code/README.md#L20-L36) reports the limiting coefficient $5/2$. [Guo's November theorem statement](https://github.com/VictorZhenyuGuo/The-No-Four-On-A-Circle-Problem/blob/dd5eb7052b864c34cb562bb41c694db080358fc0/LiteralMainTheorems.lean#L70-L72) gives the stronger lower bound $5n/2-O(n/\log n)$ for the same problem. We have not independently verified these proofs. We retain our matching calculations as method notes only and do not claim a new bound.

**Research draft.** For some absolute $c>0$ and all sufficiently large $n$, there exists a set of at least $(2+c)n$ points of $[n]^2$ with no four on a circle or a straight line.

This concerns the Erdős–Purdy problem. [Ghosal, Goenka, Grebennikov, Keevash, Kwan and Pham](https://arxiv.org/abs/2607.05255v1) (GGGKKP), Theorem 1.5, obtain $(2-o(1))n$. Their Remark 6.5 specifically suggests tracking more information and using inclusion-exclusion to go beyond two. We prove a product formula for the mean number of possible additions after their two matchings. A sparse independent sample and deletion then suffice. We make no claim to the numerical constant suggested in that remark. The upper bound quoted in [Ghosal and Goenka](https://arxiv.org/abs/2609.20447) is $5n/2-3/2$.

## 1. Matching inputs

Write $G=[n]^2$. Fix an integer $M\ge2$. Use every primitive lattice direction $d$ up to sign with $m(d)=\|d\|_\infty\le M$ as a heavy direction. Write $D$ for this finite set. All little-oh estimates first let $n$ tend to infinity with $M$ fixed. For $p\in G$ let $L_d(p)$ be the grid line through $p$ parallel to $d$. For distinct points $p,q$ write $B(p,q)$ for their perpendicular bisector and $R_B$ for reflection in $B$.

Use exactly the two matching hypergraphs of GGGKKP, Lemmas 6.3 and 6.4, with $\varepsilon=1/M$. The first chooses a red set $A$ with at most one point on each heavy line. After fixing $A$, choose a blue set $C\subseteq G\setminus A$ with at most one point on each heavy line, requiring also that all bisectors of red-blue pairs in heavy directions are distinct. The blue hyperedge for $p$ records the heavy lines through $p$ and, for each such line containing a red point $a$, the bisector $B(a,p)$, using private dummies for missing points.

We use the following details of those lemmas and their proofs.

* Each hypergraph has maximum degree at most $n$, codegrees at most $O_M(n^{0.1})$ and fixed uniformity. For the blue hypergraph the codegree bound uses the red tests in Lemma 6.3(c,d), which we retain.
* Each matching gives $n-o(n)$ points. Any specified $h$ distinct red points occur with probability at most $(2/n)^h$ for any bounded $h$, and likewise for blue points conditional on the red set. In particular these bounds multiply for jointly specified colours.
* At either stage we may additionally track finitely many nonnegative weights on unordered sets of $h\ge1$ distinct hyperedges, supported on matchings. Write $W$ for the sum of such a weight, and $\Delta_j$ for its largest sum over sets containing any prescribed $j$ edges. If
$$
W=O_M(n^{h+2}),\qquad \Delta_j=O_M(n^{h+1-j})\quad(1\le j\le h),
$$
then its sum on the matching is $W/n^h+o_M(n^2)$.

Indeed apply GGGKKP Lemma 2.2 with $\Delta=n$, $\delta=0.1$, adding these weights to the original tests and increasing the fixed maximum test size as necessary. The error from $B_n$ in that lemma is $O_M(n^{1.1})$. The new exponent in the relative error is still positive, and the spread bound applies to any fixed number of edges for large enough $n$. The blue tests may depend on the fixed red outcome. The original size and codegree tests remain valid with these parameters.

## 2. Blocked points and a moment formula

Let $S=A\cup C$. For $x\notin S$ and a slot $i=(d,\sigma)$, where $d\in D$ and $\sigma$ is red or blue, consider the event that there are distinct points
$$
y\in L_d(x)\text{ of colour }\sigma,\qquad u\in A,\quad v\in C,\quad B(u,v)=B(x,y).
$$
Its indicator is $I_i(x)$. The triple is unique when it exists, by the line and bisector matching conditions. Indeed $uv$ must be parallel to $d$. A point with no event can be added without making four collinear on a heavy line or forming an isosceles trapezium with parallel sides in a heavy direction. The line condition already follows from the two colours. For the trapezium condition a pair opposite $xy$ must have the same bisector and have one point of each colour.

Define the deterministic quantity
$$
b_d(x)=n^{-3}\sum_{y\in L_d(x)\setminus\{x\}}\#\{u\in G:R_{B(x,y)}(u)\in G\}.
$$
Allow fixed points and coincidences in this count. We claim that for every subset $J$ of slots
$$
\mathbb E\sum_{x\notin S}\prod_{i\in J}I_i(x)
=\sum_{x\in G}\prod_{(d,\sigma)\in J} b_d(x)+o_M(n^2).\tag{1}
$$
The empty case uses $|S|\le 2n$. Fix a nonempty $J$ with $k$ slots. Put $r$ and $s$ equal to the numbers of red and blue labels in its $k$ triples, so $r+s=3k$.

### Generic configurations

A formal configuration has free variables $x$, one nonzero integer $t_i$ and a grid point $u_i$ per slot, with
$$
y_i=x+t_i d_i,\qquad v_i=R_{B(x,y_i)}(u_i).
$$
Require $y_i,v_i\in G$. The number of configurations is
$$
T=n^{3k}\sum_x\prod_{(d,\sigma)\in J}b_d(x).
$$
Every point is affine linear in the $2+3k$ scalar variables, which range over intervals of length $O(n)$. We discard the following exceptions, together costing $O_M(n^{3k+1})$ configurations.

1. Any coincident labels, including coincidences with $x$.
2. Any heavy parallelism between two triple labels except $u_i v_i$ and $y_i y_j$ for $d_i=d_j$, in each case with their specified direction.
3. Two disjoint pairs among the allowed parallelisms with the same bisector.

Here and below, parallelism of two points refers to the direction of their joining line. Each exception imposes a nontrivial affine equation. For the first two assertions, moving $u_i$ moves either $u_i$ or $v_i$ freely in the plane if only one occurs in the comparison. Their own difference is along $d_i$ and can vary nontrivially. Two $y$ labels in different directions have independent displacements. For the last assertion only pairs in the same direction $d$ need comparison. In coordinates $d\cdot p/\|d\|^2$ the bisector levels relative to $x$ are $t_i/2$ and $(t_i+t_j)/2$, respectively, so equality for distinct pairs imposes a nontrivial equation. This proves the claimed loss. In particular all red labels in the surviving configurations meet the first matching constraints, and no two blue labels share a heavy line. In the $y_i y_j$ exception the two colours necessarily differ.

### Repeated labels in actual witnesses

For actual witnesses with distinct labels, each discarded configuration has expected contribution at most $(2/n)^{3k}$. Repeated labels require a separate estimate. For fixed $x$, expose the slots in order. Count choices weighted by $n^{-1}$ for every distinct point label as it first appears. Up to a constant depending on $M$, joint spread bounds the desired expectation by this weighted count. Restrict throughout to witnesses compatible with the matching rules and $x\notin S$.

Each new slot costs $O_M(1)$ in weighted count. A fresh $y$ has $O(n)$ choices, and an old one has boundedly many. Once $y$ is fixed, two fresh endpoints $u,v$ have $O(n^2)$ choices. If either is old there are boundedly many choices since reflection determines the other. The **first** slot with any repetition saves a factor $n^{-1}$, as follows.

* If $y$ is old, it cannot equal a preceding $y$ since their directions or colours differ. A preceding $u$ or $v$ on $L_d(x)$ imposes a genuine linear equation on the earlier free variables, even at fixed $x$. This saves the factor in counting that prefix, whose labels were all distinct.
* For fresh $y$ and exactly one old endpoint the saving follows from boundedly many choices for the fresh endpoint. If both endpoints are old their bisector determines $y$ by reflection of $x$, saving the factor in the choice of $y$.

Within a slot there are no repetitions since reflection interchanges $x,y$ and $x$ is absent. Thus repeated labels contribute $O_M(n)$ after summing over $x$.

### Tracking the two matchings

On red $r$-sets put the weight counting surviving formal configurations with exactly that set of red labels. Its total is $T+O_M(n^{3k+1})$. Divide this weight by $n^s$ for the red test. Fixing $j\ge1$ red labels costs at least $j+1$ scalar parameters. Indeed, at fixed $x$, each prescribed $y$ costs one parameter and each prescribed $u$ costs two, independently. If only $y$ labels are prescribed, $x$ itself lies on a fixed line, saving one more. There are boundedly many assignments of the fixed points to labels. This verifies the red test bounds in Section 1. Consequently the number $F(A)$ of surviving configurations with the red labels selected satisfies
$$
F(A)/n^s=T/n^{r+s}+o_M(n^2).
$$

For the second test, count these configurations on their unordered blue $s$-sets, dropping those using a point of $A$ as blue or whose blue edges fail to form a matching. Before these drops the total is $O_M(n^{s+2})$ by direct counting. At fixed $x$ a red $y$ is determined on its line, a blue $y$ has $O(n)$ choices, and $u$ has at most $n$ choices, determining $v$. Here $|A|\le n$ by the rows.

To verify the blue test bounds, a prescribed blue $y$ saves one parameter and restricts $x$ to a line. A prescribed $v$ determines $u$ as the unique red point on $L_d(v)$, saving one parameter. If some prescribed $v$ occurs and no $y$ is prescribed, take one such slot. For blue $y$ the equation $y=R_{B(u,v)}(x)$ saves an extra parameter. For red $y$ the same equation restricts $x$ to the reflected red set of size at most $n$. These give the required extra saving in all cases. Dropping configurations can only decrease the codegrees.

We bound the expected number of drops divided by $n^s$. A blue label already red costs an extra $O(1/n)$ by red spread, so contributes $O_M(n)$. No heavy line is shared by blue labels. A collision of bisectors between two blue labels $p,q$ would require red partners $a,b$ with $B(p,a)=B(q,b)$, in some common heavy direction. The partners are distinct by reflection. If both are red labels of the configuration, genericity excludes this collision. If just one is a red label, it determines the other by reflection, costing one additional red point. If neither is a red label, there are $O_M(n)$ choices of the first along a heavy line and the second is determined, costing two additional red points. In either case red spread gives a bound $O_M(n^{-r-1})$ per configuration including the original red choices. Summing and dividing by $n^s$ gives $O_M(n)$.

The blue test now counts actual selected configurations up to $o_M(n^2)$ in expectation after normalization of its input total by $n^s$. Finally the unwanted case $x\in S$ costs $O_M(n)$ in expectation by joint spread for one additional point. This proves (1).

## 3. Uniformly many possible additions

Let $U$ be the set of points outside $S$ with no event in any slot. By finite inclusion-exclusion,
$$
\mathbb E|U|=\sum_{x\in G}\prod_{d\in D}(1-b_d(x))^2+o_M(n^2).
$$
There is an absolute $a>0$, independent of $M$, such that the sum is at least $an^2$ for all sufficiently large $n$ depending on $M$.

Indeed for $m=m(d)\ge2$ there are at most $n/m$ choices of $y$ other than $x$ on the line. For a fixed reflection write $v=u+hd$ with $|h|\le n/m$. For each integer $h$ the possible $u$ lie on a line perpendicular to $d$, giving at most $1+n/m$ points. Thus $b_d(x)\le 2/m^3+o_M(1)\le 3/m^3$ for large $n$. There are at most $4m$ directions of norm $m$.

For $m=1$ we can use symmetries of the square to take $d=(1,0)$ or $(1,1)$. In the horizontal case reflection sends the first coordinate $z$ to $K-z$ with $K=2x_1+t$, where $y=x+td$. In the diagonal case it sends $(z,w)$ to $(K-w,K-z)$ with $K=x_1+x_2+t$. Thus at most $n\max(0,n-|K-(n+1)|)$ points stay in the grid. At most $n/2+O(1)$ choices of $t$ have $|K-(n+1)|<n/4$. Hence $b_d(x)\le 7/8+O(1/n)\le9/10$. We may take
$$
a=10^{-8}\prod_{m=2}^\infty (1-3/m^3)^{8m}>0.
$$

## 4. Sparse addition

Independently mark each grid point with probability $\lambda/n$, where $0<\lambda\le1$, and add the marked points of $U$ to $S$. The expected size is at least $(2+\lambda a-o_M(1))n$.

GGGKKP Lemmas 3.2, 6.1 and 6.2 bound the number of grid quadruples on light lines or forming light isosceles trapezia by $O(n^5/M)$, and the number of cyclic quadrilaterals other than isosceles trapezia by $o(n^5)$. The total number of forbidden quadruples is $O(n^5)$, by the same bounds with $M=1$ and the elementary $O(n^5)$ count in each of the four remaining directions (choose a line and four points, or a bisector and two reflected pairs).

Any forbidden quadruple with at most one added point must be in the light or non-trapezium counts by the definition of $U$ and the two matching conditions. Its inclusion probability is at most $(5/n)^4$ by spread and independent marking. For any quadruple the probability of inclusion with at least two added points is $O(\lambda^2/n^4)$ by choosing their positions and using the same bounds. Thus deleting one point per forbidden quadruple costs in expectation at most
$$
(K/M+K\lambda^2+o_M(1))n
$$
for an absolute $K$. Choose $\lambda$ so $K\lambda^2\le a\lambda/4$, then fix $M$ so $K/M\le a\lambda/4$. For sufficiently large $n$ some outcome after deletion has at least $(2+a\lambda/3)n$ points, as claimed.
