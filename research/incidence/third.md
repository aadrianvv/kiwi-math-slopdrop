# A third matching gives a lower bound of $13n/6-o(n)$

**Prior work and withdrawal from the estimates.** [Hara's November supplement](https://github.com/renomu/No-Four-on-a-Circle-Problem-in-the-Grid/blob/2181ef8a1fd85602f7910ef985945ee0d103ab62/JCTA_Supplementary_Code/README.md#L20-L36) reports the limiting coefficient $5/2$. [Guo's November theorem statement](https://github.com/VictorZhenyuGuo/The-No-Four-On-A-Circle-Problem/blob/dd5eb7052b864c34cb562bb41c694db080358fc0/LiteralMainTheorems.lean#L70-L72) gives the stronger lower bound $5n/2-O(n/\log n)$ for the same problem. We have not independently verified these proofs. We retain our matching calculations as method notes only and do not claim a new bound.

This supplement uses Sections 1–3 of [the basic argument](PROOF.md). We follow the suggestion in GGGKKP, Remark 6.5, of a third application of their matching lemma. The issue is that admissibility is correlated along a line and among the candidate points for a given bisector. We estimate degree moments by retaining different subsets of the blocking events in each case.

**Claim.** For every $\eta>0$ and all sufficiently large $n$, there are at least $(13/6-\eta)n$ points of $[n]^2$ with no four on a line or circle.

## 1. Sampling and the third hypergraph

Keep $M\ge2$ fixed. Use the first two matchings with finitely many additional tests specified below. In this supplement $o(1)$ may depend on $M$ and on any fixed moment order $h$. Write
$$
P(x)=\prod_{d\in D}(1-b_d(x))^2,\qquad
f(z)=\tfrac14+(z-\tfrac12)^2,\qquad
w(x)=f(x_1/n)f(x_2/n).
$$
Section 3 actually bounds $P(x)$ below pointwise by an absolute $a>0$, independent of $M$, for all sufficiently large $n$. Independently of the matchings and across grid points, mark each $x$ with probability
$$
q(x)=a\,w(x)/P(x).
$$
Let $T$ consist of the marked points of $U$. By (1) with the additional deterministic weight $q(x)$, followed by inclusion-exclusion,
$$
\mathbb E |T|=\sum_{x\in G}q(x)P(x)+o(n^2)=(a/9+o(1))n^2,
$$
since $\int_0^1f=1/3$. Bounded nonnegative weights on the root $x$ are allowed throughout (1) by multiplying each configuration's weight by that factor. The matching lemma tracks the resulting additional tests.

For each $x\in T$ put in one edge containing all heavy lines through $x$ and all bisectors $B(x,p)$ with $p\in S$ on these lines. Use separate vertex types for lines and bisectors. In each direction there are two places for bisectors, filled with private dummy vertices as needed. Real bisectors are identified regardless of the colour of $p$. This gives a $3|D|$-uniform hypergraph. Each matching yields points that can be added simultaneously while avoiding every heavy obstruction. Indeed each heavy line gains at most one point. If an isosceles trapezium uses two or more new points, each parallel side must have exactly one, which would repeat a bisector. With fewer new points we use the definition of $U$ and the properties of $S$.

Each line has degree at most $n$, and each bisector at most $2n$, since reflection takes its candidates injectively into $S$. There are at most $C_M n$ real vertices for some $C_M$ depending only on $M$. For fixed $d$ a line is specified by $d^\perp\cdot x$ and a bisector by $d\cdot(x+p)$.

## 2. Three moment estimates

Write $D_v$ for a real vertex degree. Call an axis line complete if it contains both a red and a blue point. There are always $o(n)$ incomplete axis lines, by the sizes of the two matchings. Set $D_v^*=0$ there and $D_v^*=D_v$ elsewhere. For each fixed positive integer $h$ we will arrange
$$
\mathbb E\sum_v (D_v^*)^h\le C_M n^{h+1}(2a/3)^h+o(n^{h+1}). \tag{2}
$$
In particular $C_M$ does not depend on $h$. We describe the estimates and prove the required extension of (1) in Section 3.

We use the following uniform bounds. For horizontal $d$ and $z=x_1/n$ we have $1-b_d(x)=f(z)+O(1/n)$, by summing $1-|z+t-1|$ over $t=y_1/n$ and dividing by $n$, with error $O(1/n)$. For vertical $d$ exchange coordinates. For the positive diagonal and $(z,t)=x/n$,
$$
b_d(x)=\frac{2-\max(z,t)^3-(1-\min(z,t))^3}{3}+O(1/n).
$$
Indeed, the retained fraction of the grid under reflection is $(1-|K/n-1|)^2+O(1/n)$ for the $K$ of Section 3 of the basic proof. Integrate over $K/n$ from $\max(z,t)$ to $1+\min(z,t)$. In particular $1-b_d(x)$ is at least each of $f(z)+1/6$ and $f(t)+1/6$, up to $O(1/n)$. Reflection of the square gives the other diagonal since $f(1-z)=f(z)$. For $m(d)\ge2$, $1-b_d(x)\ge3/4-o(1)$ by the bound $2/m^3+o(1)$ in the basic proof.

In estimating $h$th powers one may restrict to ordered **distinct** roots $x_1,\ldots,x_h$ at a cost of $O_{M,h}(n^h)$ over all vertices. In the following formulas sums are over all vertices of the specified type and direction, with the errors taken after summation. We write $L$ for a grid line and $B$ for a bisector with normal $d$.

* **Non-axis lines.** Drop both slots of direction $d$ at each root in $L$, retaining all other slots. By inclusion-exclusion and Section 3 the expected sum of powers is at most
$$
\sum_L \left(\sum_{x\in L} \frac{a\,w(x)}{(1-b_d(x))^2}\right)^h + o(n^{h+1}).
$$
For diagonal lines the summand inside the inner sum is at most $(9/16+o(1))a$, using $f/(f+1/6)\le3/4$ on both coordinates. For the remaining lines it is at most $(4/9+o(1))a$. Each line has at most $n$ points.

* **Axis lines.** On a complete line $L$ prescribe its unique red and blue points $r,b$. In direction $d$ the two slots now have prescribed partners $r,b$ common to all the roots. Retain all slots. For distinct $x,p\in L$ put
$$
c(x,p)=n^{-2}\#\{u\in G:R_{B(x,p)}(u)\in G\}.
$$
The expected sum of powers is at most
$$
\sum_L\frac1{n^2}\sum_{\substack{r,b\in L\\r\ne b}}
\left(\sum_{x\in L\setminus\{r,b\}}
\frac{a\,w(x)(1-c(x,r))(1-c(x,b))}{(1-b_d(x))^2}\right)^h+o(n^{h+1}).
$$
For horizontal $L$ at height $nt$, with $R=r_1/n$ and $H=b_1/n$, the inner sum divided by $an$ equals
$$
f(t)\int_0^1\frac{|z+R-1||z+H-1|}{f(z)}\,dz+o(1).
$$
This follows uniformly from the reflection formula for the axis direction. By separate convexity it suffices to bound the integral at $R,H\in\{0,1\}$. By Cauchy–Schwarz and symmetry it is at most $\int_0^1 z^2/f(z)\,dz=1$, since $[z^2+(1-z)^2]/2=f(z)$. Thus the bound is $1/2+o(1)$, also for vertical lines.

* **Bisectors.** For a candidate $x$ at $B$ prescribe its old partner $p=R_B(x)\in S\setminus B$ and its colour. Drop the slot of this colour in direction $d$, keeping all others, including the opposite colour in direction $d$. Thus the expected sum of powers is at most
$$
\sum_B\left(\frac2n\sum_{\substack{x\in G\setminus B\\ R_B(x)\in G}}
\frac{a\,w(x)}{1-b_d(x)}\right)^h+o(n^{h+1}).
$$
Here $2/n$ accounts for the two choices of colour of each prescribed partner and its selection. Enlarge the inner domain to all of $G$. For the axis directions $w/(1-b_d)$ is the $f$ of the other coordinate up to $o(1)$. For diagonals we have $1-b_d\ge5/12-o(1)$ and for other directions $1-b_d\ge3/4-o(1)$. Since the grid mean of $w$ tends to $1/9$, in every case the bound inside parentheses is at most $(2a/3+o(1))n$.

All factors after inclusion-exclusion are nonnegative, so extending the sums to allow repeated roots in the displayed upper bounds is legitimate. These estimates imply (2).

## 3. Justification of the joint moments

Here are details to handle dependence in the three estimates. Fix one type and direction, the order $h$, and in the bisector case a list of partner colours. Sum over the following initial data.

1. For a non-axis line, choose the line and $h$ distinct roots on it.
2. For an axis line, also choose the distinct prescribed partners $r,b$ on that line, different from all roots.
3. For a bisector, choose the bisector and $h$ distinct prescribed partners $p_j$ of their assigned colours, setting $x_j=R_B(p_j)$. Require all roots to lie in $G$ and to be disjoint from all partners.

In all cases require the prescribed partners to be selected and the roots to be outside $S$. Write $l$ for the number of partners, respectively $0,2,h$. For each root choose any subset of its retained slots. In the expectation of the sum over initial data of the indicators of these requirements times the chosen slot indicators and $\prod_j q(x_j)$, the following replacement rules incur total error $o(n^{h+1})$:

* give the partners the factor $n^{-l}$ and ignore exclusion of the roots from $S$,
* replace each chosen slot $(e,\sigma)$ at $x_j$ by $b_e(x_j)$, except for the axis slots with prescribed $y=r$ or $b$ in case 2, which are replaced by $c(x_j,y)$.

These rules give exactly the three estimates by expansion. In case 2 a complete line has just one ordered choice of its two actual partners. In case 3 each root incident with $B$ has just one actual partner and colour there.

### Counting generic configurations

Use the formal configurations of the basic proof. The initial data have $h+1+l$ scalar parameters of range $O_M(n)$. For lines use the level of the line and one free coordinate per root or partner. For bisectors use the level of $B$ and two coordinates per partner. All expressions are affine over the rationals. A chosen slot with free $y$ adds three parameters, and a slot with prescribed $y$ adds only the two coordinates of $u$. Each adds respectively three or two coloured labels. Denote the total red and blue label counts, including the initial partners once each, by $r_0,s_0$, and put $N=r_0+s_0$. Thus the total parameter count is $h+1+N$. Before discards, the formal count weighted by $\prod_j q(x_j)$ and divided by $n^N$ is exactly the proposed replacement sum.

Discard coincidences among labels or with roots. Among coloured labels allow only the following heavy pairs:

* the pair $u,v$ in each slot,
* two $y$ labels at the same root in the same direction, including the pair $r,b$ in case 2 whether or not its slots are chosen,
* in case 3 the pair of $p_j$ with the free $y$ in direction $d$ at root $j$, if present.

Each pair must have its indicated direction. Discard equal bisectors of distinct allowed pairs. These discards cost $O_{M,h}(n^{h+N})$ formal configurations. To see the required nontrivial equations, a lone endpoint $u$ or $v$ of a slot can move freely in the plane, and their own difference varies along the slot direction. A free $y$ varies along its direction, so a forced parallelism with another label requires that label to lie identically on the same line. At different roots on a common line the direction of that line has no free $y$. In the bisector case different partners vary independently and the sole forced partner on a free $y$ line is the one listed. At a single root the only remaining possibility is the same direction. Coincidences similarly impose genuine equations.

For bisectors in any fixed direction $e$ use the level $e\cdot(p+p')$ of a pair $p,p'$. The $u,v$ levels equal those of $x_j,y$. A free $y$ displacement enters just its own slot level and possibly the level of its pair with a second $y$ or a partner. The second $y$ has a separate free displacement, and in the partner comparison the two levels differ by $d\cdot(x_j-p_j)\ne0$. For prescribed axis slots the levels are the sums of a root coordinate and a partner coordinate, or the sum of the two partner coordinates, all distinct as linear forms. This proves the claimed savings. All allowed pairs have opposite colours.

### Actual coincidences

As in the basic argument, configurations with distinct labels contribute $O(n^{-N})$ each in expectation. For repeated labels count with a factor $1/n$ per distinct coloured point when first introduced, using spread. Expose all initial data first and then the slots. The initial cost is $O(n^{h+1})$, and each slot costs $O(1)$, including a prescribed slot where $y$ has already been counted by design. We check that the first unintended repetition saves $1/n$.

A free $y$ repeating a previous label requires the latter to lie on its line. This imposes a nontrivial equation on the preceding parameters by the same variations as above, except for another $y$ in that slot direction at the same root or the bisector partner in case 3. In both exceptions the colours are different. If exactly one endpoint $u,v$ is old, the other has boundedly many choices and is fresh. If both are old, they determine the free $y$. For a prescribed $y$ instead, their bisector must already equal $B(x_j,y)$. Either their required parallelism costs an equation on the preceding parameters, or their level is one of the allowed levels above, distinct as a form from this new prescribed slot level. These cases save $1/n$ as well. Within a slot there are no repetitions since the root is absent. Thus repeated labels contribute $O(n^h)$ in expectation.

### Matching tests

Apply the two tests in Section 2 of the basic proof with the configuration weights above. We spell out the parameter savings. In the red test divide the generic count on each red set by $n^{s_0}$, then normalize by $n^{h-1}$ so the target scale is $n^2$. Fixing $j\ge1$ red labels saves at least $j+1$ parameters. Each $u$ saves two and each free red $y$ saves one. Each red bisector partner saves two, and a prescribed red axis partner fixes both its coordinate and the line level. If only free $y$ labels are fixed, one root lies on a fixed line, saving an extra parameter because that root ranges in two dimensions before the constraints. Assignments of fixed labels to roles have bounded multiplicity. These are precisely the test bounds of Section 1 of the basic proof.

After selecting red, the count before blue drops is $O(n^{h+1+s_0})$. In the initial data a red axis partner is determined by the line, and a red bisector partner has at most $n$ choices. For each slot a free red $y$ is determined on its line, a free blue $y$ has $O(n)$ choices, and $u$ has at most $n$ choices, determining $v$. The blue test divides by $n^{h-1}$. Fixing $j\ge1$ blue labels again saves at least $j+1$ parameters in this count, as follows.

* A fixed blue axis partner determines its coordinate and the level, and a fixed blue bisector partner saves two coordinates. Each fixed free blue $y$ saves one choice, and each fixed $v$ determines $u$ by the unique red point on its line, saving one choice.
* If there is no fixed partner but there is a fixed free blue $y$, the corresponding root must lie on its line of direction $e$. For a line of roots this saves one more parameter because $e\ne d$. For bisectors with a blue partner it restricts that partner to a reflected line. With a red partner and $e\ne d$, the choice of the red partner determines the bisector level since varying that level moves the root along $d$. If $e=d$, the red partner must lie on the specified line and is unique.
* If only $v$ labels are fixed, choose one of them. Write $B'=B(u,v)$. A free blue $y=R_{B'}(x_j)$ is determined, saving one extra choice. A prescribed axis $y$ determines the root once the partners are chosen, saving its coordinate. A free red $y$ restricts the root to $R_{B'}(A)$ of size at most $n$. On a line of roots this saves one choice from the joint choice of level and root coordinate. In the bisector case with a blue partner this saves one coordinate. With a red partner, each root determines $p_j$ as the unique red point on $L_d(x_j)$ and hence determines $B=B(x_j,p_j)$. Thus the joint choice of $B,p_j$ has only $O(n)$ possibilities instead of $O(n^2)$.

All other choices above admit the stated upper bounds uniformly once the restricted variables are fixed. If a colour has no labels, simply omit its test.

As in the basic proof drop configurations whose blue labels are red or whose blue edges conflict. Genericity excludes shared blue lines and bisector collisions using only prescribed configuration labels. For a new bisector collision one additional red partner is determined if the other is a configuration label, and otherwise two additional red partners admit $O_M(n)$ choices together. By red spread the expected dropped count divided by $n^{s_0}$ is $O(n^h)$. Excluding roots in $S$ costs $O(n^h)$ by joint spread. Undoing the normalization of both tests proves the replacement rules. For fixed $h,M$ only finitely many tests have been added.

## 4. Pruning and completion

For any fixed $M$, with probability $1-o(1)$ all codegrees of the third hypergraph are $O(n^{0.1})$. To see this use the $(4/n,k)$-spread bound for $S$ for every fixed $k$. Two line vertices or a pair involving a dummy give codegree at most one. For a line and a bisector, candidates reflect into $S$ on a fixed reflected line of at most $n$ grid points. The expected number of $k$-subsets there in $S$ is $O_k(1)$. For two distinct bisectors $B_1,B_2$, candidates $x$ require distinct points $R_{B_1}(x),R_{B_2}(x)$ in $S$. On the grid these pairs form a graph with at most $n^2$ edges, maximum degree two and multiplicity at most two, by injectivity of each reflection. If the codegree exceeds $n^{0.1}$ there is a matching of size $\Omega(n^{0.1})$ in this graph induced on $S$, by greedily selecting edges. The expected number of $k$-edge matchings there is at most $n^{2k}(4/n)^{2k}$. Thus in either case the failure probability per pair is $O_k(n^{-0.1k})$ by counting $k$-subsets of a large set or large matching. Take $k=40$, requesting spread through order $2k=80$ in the first two matchings, and sum over the $O_M(n^2)$ real vertex pairs. If the codegree bound fails, discard all edges at expected cost $o(n^2)$.

Fix $\xi>0$, set $\beta=2a/3$ and $\Delta=\lceil(1+\xi)\beta n\rceil$. Delete all edges at incomplete axis lines and all edges at vertices with degree greater than $\Delta$. By (2) the expected loss, including codegree failures, is at most
$$
o(n^2)+\Delta^{1-h}\mathbb E\sum_v (D_v^*)^h
\le \big(C_M\beta(1+\xi)^{1-h}+o(1)\big)n^2.
$$
Apply GGGKKP Lemma 2.2 conditionally on the previous choices to the remaining hypergraph, with this $\Delta$, $\delta=0.1$ and the size test. Its degree, codegree, uniformity and edge count meet the hypotheses for large $n$. If $E$ edges remain, the resulting matching has size $E/\Delta+o(n)$ uniformly, and conditional spread at most $(2/(\beta n),4)$. Hence the expected number of new points is at least
$$
\left(\frac{1}{6(1+\xi)}-C_M(1+\xi)^{-h}-o(1)\right)n.
$$

By Fact 2.3 of GGGKKP the union with $S$ is $((4+2/\beta)/n,4)$-spread, with an absolute constant independent of all choices of $M,\xi,h$. Only light or non-trapezium obstructions remain. As in Section 4 of the basic proof, deleting one point per obstruction costs at most $(K/M+o(1))n$ in expectation for some absolute $K$. First choose $\xi$ small, then $M$ large, then the fixed order $h$ large in terms of $M,\xi$, so the three losses from $1/6$ are each less than $\eta/4$. Taking $n$ sufficiently large and using $|S|=2n-o(n)$ proves the claim by averaging.
