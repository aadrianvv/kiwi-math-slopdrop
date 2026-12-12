# The square-root law just above the Erdős book threshold

Research draft. Let $\beta(n,m)$ be the minimum possible maximum edge codegree among $n$-vertex, $m$-edge simple graphs. Erdős, Faudree and Rousseau introduced this function in 1994. For $m>n^2/4$, the Edwards and Khadžiivanov–Nikiforov threshold gives $\beta>n/6$ and the Edwards bound gives $\beta\ge 2m/n-n/3$. See [Bollobás and Nikiforov, §§1–2, Corollaries 2–3 and Examples 4–5](https://arxiv.org/abs/math/0405080).

**Proposed theorem.** Write $u=m-n^2/4$. For $0<u=o(n^2)$,
$$
 \beta(n,m)=\frac n6+\frac{\sqrt u}{3}+O(1+u^{3/2}/n^2). \tag{1}
$$
In particular for $1\ll u\ll n^2$ the increment over $n/6$ is asymptotic to $\sqrt u/3$. For $0<u=o(n^{4/3})$ we also give an **exact integer test** in a bounded number of variables, valid for sufficiently large orders along every such sequence. The proof uses the [finite quadratic identities](supporting/threshold/grid.json) verified in §6.

The proof uses our [Edwards stability draft](p7f-edwards-stability.md). The [interior grid argument](p7h-exact-intervals.md) concerns denser points. At this endpoint the extra possible neighborhoods of high-degree vertices matter. A grid alone with all twelve cells nonempty permits at most $9h^2/2$ extra edges at cap $n/6+h$, by the same calculation as §1 of the interior argument, valid also for $s=4$. A single additional vertex class can double that gain.

## 1. Two programs for the excess at a given cap

We describe the programs with order $N$ and cap $B=N/6+h$, $h\ge0$. The optimization variables are real deviations from a regular example. Ignore positivity of the original cell sizes in the real programs, which give homogeneous formulas independent of $N$. We show that the maximum over the two programs is $9h^2$.

### Complementary pairs

Use $p=3$ or $6$ pairs of cells with signs $+,-$. Put $S_{ii}=0$ and let $S_{ij}=1$ for distinct indices if $p=3$. For $p=6$ take one distinguished index joined with sign $1$ to the others, and use sign $1$ along a five-cycle on those others, $-1$ on its diagonals. The two cells of each pair are joined. Between distinct pairs join signs whose product is $S_{ij}$. These are the prism and the complement of the icosahedron as in the [book threshold proof](p7i-triangle-densities.md).

Use cell sizes $N/(2p)+x_i^\pm$. Require $\sum x_i^\pm=0$ over all cells. For each adjacent cell pair in different index pairs require the sum of deviations on their common neighbor cells to be at most $h$. Indeed there are $p/3$ such cells, while matched cells within an index pair have no common neighbors. Maximize
$$
 E=\sum_{a\sim b}x_ax_b, \tag{2}
$$
counting unordered cell edges. The corresponding complete blow-up has $N^2/4+E$ edges by regularity.

For the prism each deviation is at most $h$. If the vectors of top and bottom deviations are $x,y$ and $X=\sum x_i=-\sum y_i$, then $E=X^2-\|x-y\|^2/2\le X^2/3\le3h^2$.

For $p=6$ write $x_i^\pm=d_i\pm q_i$, $r_i=h/2-d_i$. Then $\sum r_i=3h$ and
$$
 E=q^T(S-I)q,\qquad |q_i-S_{ij}q_j|\le r_i+r_j\quad(i\ne j).
$$
Indeed common-neighbor cell pairs run over all pairs of distinct indices with sign product $-S_{ij}$, as is directly checked on the five-cycle. Here is a short bound $E\le 9h^2$. Write $q_i=s_i y_i$ with $y_i\ge0$ and $s_i=\pm1$, and put $T_{ij}=s_i S_{ij}s_j$. Either the graph of negative entries of $T$ contains a perfect matching, or it is a five-cycle plus an isolated vertex. The [case check](supporting/threshold/check.py) verifies this dichotomy over all 64 choices. In the first case adding the inequalities $y_i+y_j\le r_i+r_j$ along the matching gives $\sum y_i\le3h$, which suffices since $E\le(\sum y_i)^2$.

In the second case write $x$ for the isolated value, $r_0$ for its parameter and $z$ for the sum of the five other values. On those five vertices the positive graph is also a five-cycle, and $\sum_{ij\text{ positive}}y_i y_j\le z^2/4$ counting unordered edges there. Indeed merge any two nonadjacent positive masses onto the vertex with larger neighbor sum until only a clique remains. Thus the contribution from those five coordinates to $E$ is at most $4(z^2/4)-z^2=0$. Adding the negative cycle inequalities gives $3h\ge z+r_0$. Adding the five inequalities incident to the isolated vertex gives $3h\ge5x-z-4r_0$. Combining in ratio $4:1$ gives $3h\ge x+3z/5$. Hence
$$
 E\le2xz-x^2\le(x+3z/5)^2\le9h^2.
$$

### A grid and six additional classes

Use a $3\times4$ grid, with complete adjacency between cells in different rows and columns. Grid sizes are $N/12+y_{ij}$. An additional class of size $c_P\ge0$ for each two-element column set $P$ sees exactly the columns in $P$. Additional classes are joined just for complementary sets. Write $T_i=\sum_j y_{ij}$, $U_j=\sum_i y_{ij}$. Require
$$
 \sum_i T_i+\sum_P c_P=0,\qquad
 \sum_{j\in P}y_{ij}+c_{P^c}\le h\quad\text{for all }i,P. \tag{3}
$$
The second set of constraints caps the codegrees of grid edges in the completion. For each column $j$ introduce three nonnegative variables $m_{ij}$ with
$$
 y_{ij}-m_{ij}+y_{kj}-m_{kj}\le h \qquad (i\ne k).
 \tag{4}
$$
Write $D_j=\sum_i m_{ij}$. Maximize
$$
 E=E_0-\sum_P c_P\sum_{j\in P}D_j,
 \qquad
 E_0=\sum_{i<k}(T_iT_k-y_i\cdot y_k)
 +\sum_P c_P\sum_{j\in P}U_j+\sum_{\{P,P^c\}}c_P c_{P^c}. \tag{5}
$$
The last sum counts each complementary pair once. The complete construction has $N^2/4+E_0$ edges by expansion. Remove from each additional vertex seeing column $j$ exactly $m_{ij}$ incidences into grid cell $ij$, whenever the counts are feasible. Now a surviving edge to one of the two columns has common neighbors only in the other column and outside its own row, giving (4). Edges between additional vertices have codegree zero. This realizes $N^2/4+E$ edges with the desired cap.

For a lower bound take $h=1$, $c_{\{1,2\}}=3$ with all other additional sizes and all removals zero. Use grid increments
$$
 \begin{pmatrix}
 1/2&1/2&1/2&-5/2\\
 1/2&1/2&1/2&-5/2\\
 1/2&1/2&-5/2&1/2
 \end{pmatrix}.
$$
Direct substitution gives $E=9$. Scaling works integrally whenever $3h$ and $N/12+h/2$ are integral and $N>30h$.

## 2. A preliminary estimate for the completed grid

Even without the losses in (5), $E_0\le27h^2$. Here is a change of variables proving it. Use the three sign vectors
$$
 \phi_1=(1,1,-1,-1),\quad \phi_2=(1,-1,1,-1),\quad \phi_3=(1,-1,-1,1).
$$
For each $t$ let the sizes of the additional classes corresponding to the positive and negative supports be $a_t+b_t,a_t-b_t$, respectively. Thus $|b_t|\le a_t$. Put $A=\sum a_t$, $z_t=a_t-A/3$ and write
$$
 y_i=\frac{T_i}{4}\mathbf1+\frac12\sum_t (w_{it}+b_t)\phi_t,
 \qquad R_i=h-T_i/2-A/3.
$$
Then $\sum R_i=3h$, $\sum z_t=0$, and (3) becomes $|w_{it}|\le R_i-z_t$. In particular $0\le\max z_t\le\min R_i\le h$. Orthogonality in (5) yields
$$
 E_0=-\frac32\sum_i(R_i-h)^2+3\sum_t z_t^2
 -\sum_t\sum_{i<k} w_{it}w_{kt}
 -2\sum_t(a_t^2-b_t^2).
$$
Order $R_1\le R_2\le R_3$. For fixed $t$ write $l_i=R_i-z_t$. The negative pair sum for this $t$ is at most $l_3(l_1+l_2)-l_1l_2$, by checking box corners since it is affine separately. Summing gives
$$
 E_0\le -\tfrac32\sum(R_i-h)^2+
 3(R_3(R_1+R_2)-R_1R_2)+4\sum z_t^2
 =\tfrac92h^2-6(R_3-3h/2)^2+4\sum z_t^2.
$$
Since $\sum z_t^2\le6R_1^2$ and $R_1\le(3h-R_3)/2$, the last bound is at most $27h^2$ using $R_3\ge h$.

We will use this estimate to control errors in a graph that is only approximately complete between the prescribed cells. Section 6 proves $E\le 9h^2$ with the removal costs included.

## 3. Admissible neighborhoods

Consider graphs with $e>n^2/4$ at cap $B=n/6+h$, $h=o(n)$. By Edwards' bound $h>0$ and $e=n^2/4+o(n^2)$. Pass to subsequences throughout. The [stability theorem](p7f-edwards-stability.md) gives $o(n^2)$ edits to a blow-up of one of the following fixed weighted patterns of total mass one.

* The complementary-pair examples with equal weights.
* A $3\times4$ grid of equal weights.
* $J(a,b)$ in units of $1/12$, with all nine core cells of weight one and the three extra row classes of weight $a$ and three extra column classes of weight $b$, where $a+b=1$ and $a,b>0$. Each extra class sees all core cells outside its own row or column and the extras are mutually independent. This is the grid program with the row classes forming column four, and the column classes seeing the three possible pairs from the first three columns.

Here the $J$ parameters have been passed to a limit. Zero parameters give the grid case. Each pattern cell has positive mass. Call a vertex typical if its adjacency differs from the prescribed row by $o(n)$ entries, choosing the threshold so all but $o(n)$ vertices are typical.

For any sequence of vertices with degrees at least $n/2-o(n)$, pass to limiting numbers $f_i$ of neighbors in the pattern cells, divided by $n$ and expressed in the pattern's weight units. Each $f_i$ lies between zero and the cell's weight. The sum is at least half the total weight. For each $f_i>0$, summing the $f_j$ over cells adjacent to $i$ gives at most one sixth of the total weight, by using a typical neighbor in cell $i$ and applying the cap. We classify such profiles.

**Complementary pairs.** At most one sign from each pair can occur, since the two rows are complementary and twice the cap is too small. Hence exactly one sign occurs per pair with full weight. The selected signs must induce maximum degree at most $p/3$. For $p=3,6$ this gives respectively six and twelve choices, precisely the neighborhoods of the pattern. The following exhaustive calculation also checks the common-neighbor assertion used in §1. It is included as [supporting/threshold/check.py](supporting/threshold/check.py).

**Grid.** Work in units $1/12$ and write $S=\sum f_{ij}\ge6$. Each occupied row has sum at least $S-4$, by applying the cap at an occupied entry and allowing two more in that column outside the row. If all rows are occupied then $S=6$, each row has sum two, and for every occupied entry the other two in that column must both be one. Thus two columns are used fully. If only two rows are occupied each has sum at most three by applying the cap at an occupied entry of the other row. Equality forces the supports to coincide and be full in three columns. This is a grid-cell neighborhood. One row cannot suffice.

**Interior $J$.** Write $S$ for the sum in the core alone. Since the extras weigh three in total, $S\ge3$. When no extras occur, $S\ge6$ and the preceding grid argument (with the fourth column zero) gives two full rows or two full columns. If a row extra occurs its corresponding core row has sum at least $S-2$, and likewise for columns. If three row extras occur then $S\le3$, giving equality and forcing all six extras full. Every core row and column has sum one, so at any occupied core entry of weight $f$ the adjacent core mass is $1+f$ and the adjacent extra mass is two, impossible. The same applies to three column extras.

Thus at most two extras of each kind occur, giving $S\ge4$. If two of one kind occur then $2(S-2)\le S$ so $S=4$, and two extras of both kinds occur fully. The core is the corresponding full $2\times2$ square, giving a core-cell neighborhood. Otherwise at most one extra of each kind occurs, forcing $S\ge5$. One extra alone would force $S>5$, impossible since $S-2\le3$. With one of each we get $S=5$ and the full corresponding row and column. A point on that row outside the column sees two core units and also the column extra, impossible. This proves the classification.

## 4. Completing the large cells

Call a vertex good if its degree is at least $(1/2-\gamma)n$. For any sufficiently small fixed $\zeta>0$ one may take $\gamma>0$ such that all good vertices have adjacency rows within $\zeta n$ entries of one of the profiles above. Otherwise choose exceptions with $\gamma\to0$ and pass to limiting profiles as in §3. Every identified profile is a union of whole cells, giving the contradiction. Choose $\zeta$ small so the assignment is unique and agrees with the original assignment for typical vertices. We lose $l=o(n)$ vertices which are not good. Put $N=n-l$.

The induced good graph is a subgraph of the assigned template in §1. In fact profiles corresponding to a forbidden pair have intersection strictly greater than $1/6$, and the errors $2\zeta n+o(n)$ cannot overcome that gap. This includes copies of the same profile. In the complementary-pair examples distinct nonadjacent cells have intersection $1/3$ by complementarity. In the grid, a nonedge between distinct grid cells gives at least three units in twelfths. A profile seeing columns $P$ may be adjacent to grid vertices in those columns. For a grid vertex in a column outside $P$ the intersection is four units. Two such profiles sharing a column have at least three units in common. In interior $J$ nonadjacent core cells in a common row or column share at least $2+\min(a,b)$ units. A core cell and its own row or column extra share four, and two extras share at least three.

In the pure grid limit, call the six added classes small. In all other limits there are no small classes. In particular for interior $J$, represent the row extras as column four and the column extras as additional classes, all of positive limiting size. In the pure grid limit the small classes have total size $o(n)$ since typical vertices all have grid-cell profiles. The number $M$ of missing template edges among good vertices is $o(n^2)$ by typicality and the original edit bound.

For each allowed pair of large cells, every edge in the completion has common-neighbor count at most
$$
 B'=B+O(M/n). \tag{6}
$$
Indeed, the pair has $\Omega(n^2)$ present edges. The sum of the two missing degrees over all these edges is at most $2nM$, so some present edge witnesses (6), and the completed codegree is constant on the pair. In particular (3) holds with
$$
 h'=B'-N/6=h+l/6+O(M/n).
$$
Take the error in (6) nonnegative. For complementary pairs the constraints in (2) also hold with $h'$. For interior $J$ the represented grid and positive extras satisfy (4) without removals on columns used by extras, since the corresponding large pairs are present. On unused columns $m_{ij}$ may be chosen freely subject to (4).

Using the crude upper bounds on (2) or $E_0$ gives
$$
 e\le N^2/4+27(h')^2-M+(1/2-\gamma)nl.
$$
Since $l=o(n)$, $M=o(n^2)$ and $h=o(n)$, expansion and $e>n^2/4$ give
$$
 nl+M=O(h^2),\qquad h'=h+O(h^2/n). \tag{7}
$$

To apply (5) with losses in the pure grid limit, take any vertex $v$ in a small class seeing columns $j,k$. It sees $\Omega(n)$ vertices in each of the six specified cells, by the profile approximation and small choice of $\zeta$. For a given row $i$ choose one of its neighbors in cell $ik$ of missing degree $O(M/n)$ by averaging. Their edge forces the number of actual neighbors of $v$ in column $j$ outside row $i$ to be at most $B+O(M/n)$, since the chosen endpoint sees all but $O(M/n)$ of these. Increase the constant in (6) to cover these errors. Thus the three actual missing counts of $v$ in column $j$ are feasible for (4) with $h'$. For each used column take a feasible triple with least total loss among those witnessed in this way. The sum charged in (5) is at most $M$, since it counts only missing incidences from small classes to the grid. Unused columns have no charge.

We need a quantitative version of the sharp program bound. Let $E_0$ be the completed excess, using (2) itself for complementary pairs. Define
$$
 Z=9(h')^2-(E_0-M).
$$
Then $Z\ge0$ and
$$
 M\le Z+12h'\sqrt{Z/2}.
$$
For complementary pairs or an interior $J$ limit we have $M\le Z$, using the sharp bound with no charged removals. For a pure grid let $F$ denote the total loss charged in (5), so $F\le M$. The last paragraph of §6 gives the displayed inequalities.

As $e\le N^2/4+9(h')^2-Z+(1/2-\gamma)nl$ and $h'-h=O(l+M/n)$, (7) gives
$$
 e\le n^2/4+9h^2-\tfrac12\gamma nl-Z+O(hM/n).
$$
The last error is at most $Z/2+O(h^4/n^2)$ by the estimate on $M$, $h'=O(h)$ and Young's inequality. We conclude
$$
 e\le n^2/4+9h^2-\tfrac12(\gamma nl+Z)+O(h^4/n^2). \tag{8}
$$
All bounds here hold along subsequences with fixed limit pattern. In particular the upper bound after dropping the negative terms holds along arbitrary sequences with $h=o(n)$. An unbounded error ratio would yield a subsequence on which the ratio diverges, admitting a further subsequence with the fixed limiting pattern and constants just used.

## 5. Realization, inversion and exact test

At an integer cap $B=n/6+h$ with $h=o(n)$ and $h\ge14$, take the construction in §1 on $n_0=12\lfloor n/12\rfloor$ vertices at the largest even parameter $H\le h-12$. Add the remaining at most eleven vertices into one grid cell as twins. The codegree bound increases by at most eleven. Before adding the vertices, the degree of a vertex in that cell was $n_0/2+O(H)$, so the resulting edge count is
$$
 n^2/4+9h^2+O(h+1).
$$
Thus one may take $h\le\sqrt u/3+O(1)$ to attain at least $m$ edges and delete any excess. Conversely the minimum cap now satisfies $h=o(n)$, so (8) gives $\sqrt u\le3h+O(h^3/n^2)$, proving (1).

For the exact test, at each candidate integer $B=n/6+h$ enumerate the following templates of total order $n$.

* For complementary pairs take positive integral cell sizes and the constraints of (2).
* For the grid take positive integral grid cells and nonnegative integral additional sizes, with (3). For every column used by any additional class impose (4) with nonnegative integral $m_{ij}$ at most the corresponding cell sizes. Ignore (4) on unused columns and take the losses there as zero.

Accept if any template has $n^2/4+E\ge m$. This is a polynomial number of integer choices since each size and removal lies in $[0,n]$. Both constructions realize their counts with the specified cap. Conversely for $u=o(n^{4/3})$ the optimum has $0<h=o(n^{2/3})$ by (1). The upper construction at cap $B-1$ must fall short of $m$, so $m\ge n^2/4+9h^2-O(h+1)$, trivially also for bounded $h$. By (8) applied to an optimal graph,
$$
 nl+Z=O(h+1+h^4/n^2)=O(h+1).
$$
Thus $l=0$ and $M=O((h+1)^{3/2})=o(n)$. Every $O(M/n)$ codegree error in §4 is $o(1)$, so integrality gives the exact cap in all witnessed inequalities. In the small classes use the integer triples with least observed loss as above. The resulting integer template has at least the original edge count and passes the test. The first accepted cap above $n/6$ therefore gives the exact answer for all sufficiently large orders in this range.

**Parity corollary.** For even $n$ and even $B$ with $0<h=B-n/6=o(n^{2/3})$, the maximum possible edge count under cap $B$ is exactly $n^2/4+9h^2$ for all sufficiently large orders along the sequence. In fact $3h=3B-n/2$ and $n/12+h/2=B/2$ are integers, so §1 attains this. One more edge would be in the range of the exact test, hence attainable on a template with cap at most $B$, contradicting the quadratic bounds.

## 6. The sharp grid bound

We show that the grid program has $E\le9h^2$ using [43 finite quadratic identities](supporting/threshold/grid.json), checked by [supporting/threshold/grid.py](supporting/threshold/grid.py). The construction in §1 attains equality.

In §2 relabel so $R_1=a\le R_2=b\le R_3=c$ and $z_1=u\ge z_2=v\ge z_3=-u-v$. Permuting the columns lets us order the partitions and also arrange $b_1,b_2\ge0$. Indeed choose the larger class in each of the first two partitions to be the positive support. Take their common column first, then the remaining column of each in turn, then the last column. Put
$$
 \alpha=u+2v,\quad m_j=a_j-b_j\ (j=1,2),\quad
 m=m_1+m_2,\quad d=m+D_1,\quad t=\max(0,\alpha-d).
$$
Here $0\le\alpha\le3u$, and $a_1\ge a_2\ge\alpha$ since $a_2-a_3=\alpha$.

The total penalty
$$
 P=2\sum_j(a_j^2-b_j^2)+\sum_{P'} c_{P'}\sum_{k\in P'}D_k
$$
is at least $2\alpha^2-2t^2$. For $m\ge\alpha$ this follows from $2\sum_{j=1,2}m_j(a_j+b_j)\ge2\alpha m$. Otherwise those two summands contribute at least $4\alpha m-2m^2$. The coefficient of $D_1$ is at least $(a_1+b_1)+(a_2+b_2)\ge4\alpha-m$. Thus
$$
 P\ge 4\alpha m-2m^2+(4\alpha-m)D_1
 \ge 4\alpha d-2d^2.
$$
This suffices when $d\le\alpha$. When $d>\alpha$ reduce $D_1$ on the right to $\alpha-m$.

Write $w_{ij}$ as in §2, with $i$ the row and $j$ the partition. The three losses from the box estimates are
$$
 L_j=(c-z_j)(a+b-2z_j)-(a-z_j)(b-z_j)
       +\sum_{i<k}w_{ij}w_{kj}\ge0.
$$
Since $4\sum z_j^2=6u^2+2\alpha^2$, §2 now gives
$$
 9h^2-E\ \ge\ Q:=
 \tfrac92h^2+6(c-3h/2)^2-6u^2-2t^2+\sum_j L_j.
$$
Put $r_i=R_i-u$, $s=r_1+r_2$. The expression before the losses equals
$$
 2\left[s(3u+s-r_3)+r_3^2-t^2\right].
$$
If $0\le t\le r_3$, this is nonnegative. Indeed $3u\ge t$ bounds the bracket below by $s^2-s(r_3-t)+(r_3-t)^2$.

Assume $t>r_3$. In particular $t=\alpha-d$. For all $i\ne k$ we have
$$
 R_i+R_k-2u-2t-\sum_j(w_{ij}+w_{kj})\ge0. \tag{9}
$$
In fact (4) gives $D_1\ge y_{i1}+y_{k1}-h$. Expand using §2 and
$\sum_j b_j\ge a_1+a_2-a_3-m=A/3+2(u+v)-m$ to obtain (9).

We specify the remaining check in detail. It proves $Q\ge0$ on this cone. The 15 variables in order are $a,b,c,u,v,t$ followed by the three columns of $w$ in succession. The initial nonnegative forms are
$$
 b-a,\ c-b,\ a-u,\ u-v,\ t,\ u+2v-t,
 \qquad R_i-z_j\pm w_{ij},
$$
followed by (9) for the three pairs and $t-c+u$. The sign order is minus then plus. The verifier uses zero-based indexing.

For each of partitions 2 and 3 choose an index attaining the maximum of its column of $w$. Append the two comparisons with the other entries of each column to the list of nonnegative forms. Use the two maximizing indices as a pair, or if they coincide use that index and its cyclic successor. Branch on the sign of the sum over that pair in each of columns 2 and 3, appending the corresponding signed sums. These $3^2\cdot2^2=36$ cases cover the cone. The idea is to select a pair containing a maximum from each column, since negative pair sums in (9) then force losses in the box inequalities. A few cases split further according to the signs of explicit linear forms.

At a split the table contains a coefficient vector and two subtrees. Append the negative of that form on the left and the form itself on the right. At a leaf the table gives a positive denominator and a list of terms. Each term gives a positive integer multiplier followed by either one index for a loss $L_j$, two indices for a product of nonnegative forms, or 15 coefficients for a square of a linear form. The sum of the terms equals the denominator times $Q$. The identities were found by linear programming and rational reconstruction. Checking equality uses only integer arithmetic, evaluating on the 15 unit vectors and all sums of two distinct unit vectors. This suffices for homogeneous quadratics. All 43 leaves pass.

**Slack for the missing-edge estimate.** At cap parameter $h$ let $F=\sum_{P'} c_{P'}\sum_{k\in P'}D_k$. The argument gives
$$
 9h^2-E\ge P-2\alpha^2+2t^2.
$$
For $m\ge\alpha$ the right side is at least $F$. Otherwise put $D_*=\min(D_1,\alpha-m)$. The right side is at least
$$
 F-(4\alpha-m)D_*+3mD_*+2D_*^2
$$
by expanding $t=\alpha-m-D_*$. The first two terms together are nonnegative by the coefficient of $D_1$. With $M\ge F$ and $Z=9h^2-E+M-F$ this gives $Z\ge2D_*^2$ and $M\le Z+4\alpha D_*\le Z+12h\sqrt{Z/2}$. Replacing $h$ by $h'$ gives the assertion used in §4.

## Scope and priority

This proof depends on the earlier stability classification. The global function and an effective starting order remain open here. The old examples in [Bollobás and Nikiforov](https://arxiv.org/abs/math/0405080) include the grid and prism. The interior $J$ family occurs in [Li, Liu and Ning, Example 3.11](https://arxiv.org/abs/2609.20225), as noted in the stability classification. Their focus is the spectral bound. The [minimum triangle theorem](https://arxiv.org/abs/2605.02652) optimizes another parameter. Our comparison covered both repository indexes, these papers, [Turán numbers of books in non-bipartite graphs](https://arxiv.org/abs/2508.12578), and the searches reported in the [interior draft](p7h-exact-intervals.md), including dissertation records, GitHub README metadata, Zenodo and DataCite. No matching square-root law or exact test turned up. Some indexes rate limited searches and the older literature was not comprehensively accessible. These checks do not establish priority.
