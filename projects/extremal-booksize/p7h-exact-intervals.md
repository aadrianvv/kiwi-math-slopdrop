# The minimum booksize on intervals of edge densities

**Research draft.** Erdős, Faudree and Rousseau (1994) introduced $\beta(n,m)$, the least possible maximum edge codegree among $n$-vertex graphs with $m$ edges. See [Bollobás and Nikiforov, *Books in graphs*, §§1–2 and Example 4](https://arxiv.org/abs/math/0405080). Their example gives equality in the Edwards bound $\beta\ge 2m/n-n/3$ at infinitely many densities. We propose exact values throughout a right-hand interval at each of the interior examples.

Fix $s\ge5$ and set
$$
 \alpha=\frac{s-1}{3s},\quad d=2\alpha,\quad
 \lambda=\frac{s-2}{3s},\quad C=\frac{3s(s-1)(3s-8)}{8(s-2)^2}.
$$
By a grid we mean a blow-up of $K_3\otimes K_s$. Its cells are independent sets, with edges exactly between cells in different rows and different columns.

**Theorem.** For some $\epsilon_s>0$, all sufficiently large $n$ and all integer $m$ with $0\le u=m-\alpha n^2\le\epsilon_s n^2$,
$$
 \beta(n,m)=\lambda n+\sqrt{u/C}+O_s(1). \tag{1}
$$
The exact answer is the least integer $B\ge\lambda n$ passing the test below, valid also when $3s\nmid n$. Each test takes a bounded number of arithmetic operations for fixed $s$.

**Exact test.** Write $B=(s-2)q+r$, $0\le r<s-2$, and put $K=3(sq+r)-n$. Reject if $K<0$. Otherwise take all triples $k_i\ge0$ of integers summing to $K$. For row $i$ independently take $a_i\in\{0,2\lfloor k_i/2\rfloor\}$ and distinct column labels $j_i,l_i$. Form its vector of cell sizes
$$
 x_i=(q-a_i/2)\mathbf1+
 \left(r+\frac{s-2}{2}a_i\right)e_{j_i}-(k_i-a_i)e_{l_i}. \tag{2}
$$
Use only positive sizes. The test passes if the maximum of
$$
 F(x)=\sum_{i<i'}\left(\left(\sum_j x_{ij}\right)\left(\sum_j x_{i'j}\right)-x_i\cdot x_{i'}\right) \tag{3}
$$
is at least $m$. The bounded-operation implementation is given in §4.

More precisely, for $0\le h=B-\lambda n\le\eta_s n$ with $\eta_s>0$ sufficiently small and $K\ge0$, every graph maximizing the number of edges subject to booksize at most $B$ is a grid. Its edge count is the maximum in (3). When $K<0$, no graph under this cap has at least $\alpha n^2$ edges.

## 1. The sharp real envelope for grid weights

Allow a grid of total weight $N$ with positive real cell weights and book cap $B$. The cap says in each row that deleting any two entries leaves sum at most $B$, since the other two rows support edges in every pair of distinct columns. Put $g=B/(s-2)$ and $x_i=g\mathbf1+y_i$. Let $D_i=-\sum_j y_{ij}$. By averaging the cap inequalities, $D_i\ge0$. They become $y_{ij}+y_{il}\ge-D_i$ for distinct $j,l$. Write
$$
 D=\sum_i D_i=3sg-N,\qquad
 F(x)-\alpha N^2=\sum_{i<i'}(D_iD_{i'}-y_i\cdot y_{i'})-\alpha D^2. \tag{4}
$$
The identity follows by expanding about the constant grid.

With fixed $D_i$, a linear functional of $y_i$ has a maximum at one of
$$
 D_i L_j=-D_i e_j,\qquad
 D_i H_j=D_i\left(\frac{s-2}{2}e_j-\frac12\mathbf1\right).
$$
Indeed, the minimum entry $z$ is at least $-D_i$ by summing the other lower bounds $-D_i-z$. Arrange the minimum on a least favorable coordinate. For fixed $z$ put every remaining entry at $\max(z,-D_i-z)$, adding the residual sum to a most favorable coordinate. This maximizes the functional. For $z\ge-D_i/2$ decreasing $z$ to $-D_i/2$ cannot hurt, and below that point the value is affine in $z$. This proves the assertion. Consequently we can maximize (4) by choosing one of these patterns per row, as it is affine separately with fixed deficits.

For two patterns $P,Q$ let $w(P,Q)=1-P\cdot Q$. The pair contribution is $w(P,Q)D_iD_{i'}$. Direct multiplication gives
$$
 \begin{array}{c|cc}
 &\text{same column}&\text{distinct columns}\\ \hline
 L,L&0&1\\
 H,L&A=(s-1)/2&1/2\\
 H,H&-(s-1)(s-4)/4&s/4
 \end{array}
$$
The sum of contributions is at most $AD^2/4$. Indeed if no coefficient is $A$, use $sD^2/12\le AD^2/4$. If rows 1 and 2 have coefficient $A$, the positive parts of the two remaining coefficients have sum at most $A$, including when the third column is distinct, since $s/4+1/2\le A$. Thus the sum is at most
$$
 A\left(D_1D_2+D_3\max(D_1,D_2)\right)\le AD^2/4.
$$
This bound is attained with two equal deficits on $H_1,L_1$ and zero third deficit whenever the resulting cells are positive. As $D=3s(B-\lambda N)/(s-2)$, (4) yields
$$
 F(x)\le\alpha N^2+C(B-\lambda N)^2. \tag{5}
$$

## 2. Integer grids

For a row with sum $S$, the sum of its largest $s-2$ entries is at most $B$. Hence the two smallest are at most $q$ each, so $S\le sq+r$. Put $k=sq+r-S$ and $y=x-q\mathbf1$. Now $\sum y_j=r-k$ and $y_j+y_l\ge-k$ for distinct coordinates. If $z$ is the minimum entry of $y$, then
$$
 (s-2)z\ge-(s-2)k-r,
$$
so integrality gives $z\ge-k$. As before, in maximizing a linear functional at fixed row sum, put the minimum at a least favorable coordinate, all others at $\max(z,-k-z)$ and the excess on a most favorable one. For $z\ge\lceil-k/2\rceil$, changing the minimum to $\lfloor-k/2\rfloor$ and adjusting the other entries optimally cannot decrease the objective. Below that value the expression is affine. The two endpoints $z=-k,\lfloor-k/2\rfloor$ give exactly (2). For $h=o(n)$ every row with $0\le k\le K$ so constructed is positive since $K=O_s(h+1)$ and $q\sim n/(3s)$. Conversely each of (2) satisfies the cap. Optimizing each row successively starting at a maximum proves the exact grid formula.

When $h=o(n)$ and $K\ge0$ the maximum is at least
$$
 \alpha n^2+C h^2-O_s(h+1). \tag{6}
$$
To see this take a nonnegative even $a\le K$ nearest $K/2$ with error at most one. Give the first row deficit $a$ of type $H_1$, the second deficit $K-a$ of type $L_1$, and the third zero deficit, relative to $q\mathbf1$. Add $r$ units to one entry of each row, keeping the cap. This differs entrywise by $O_s(1)$ from the real maximizing construction at the same $n,B$, because $D-K=O_s(1)$. Their edge counts differ by $O_s(h+1)$ by (4).

## 3. Why no other graphs do better

We work along arbitrary sequences with $h\ge0$ and $h=o(n)$. This suffices for a uniform interval $0\le h\le\eta_s n$ by contradiction, taking $\eta_s\to0$ and $n\to\infty$ if no such interval exists. For $K\ge0$ let $G$ maximize the edge count under the cap, and for $K<0$ suppose such a graph with at least $\alpha n^2$ edges exists. By (6) and Edwards' bound,
$$
 e(G)=\alpha n^2+o(n^2),\qquad b(G)=\lambda n+o(n).
$$
Thus the [Edwards stability theorem](p7f-edwards-stability.md) supplies a grid with cells of size $(1+o(1))n/(3s)$ within $o(n^2)$ edge edits of $G$. Set $w=n/(3s)$ and call a vertex typical if its incident errors are at most $o(n)$, with the threshold chosen so all but $o(n)$ vertices are typical.

We claim that for any sufficiently small fixed $\zeta>0$, there is $\gamma>0$ such that every vertex of degree at least $(d-\gamma)n$ differs on at most $\zeta w$ entries of its adjacency row from the grid neighborhood of some cell. To prove this take a sequence of putative exceptions with degree at least $(d-o(1))n$. Pass to limits $f_{ij}\in[0,1]$ for the numbers of their neighbors in the cells divided by $w$. Put $S=\sum f_{ij}\ge2(s-1)$. For every $f_{ij}>0$ there is a typical neighbor in that cell, and the cap on their edge gives
$$
 \sum_{a\ne i,\,b\ne j} f_{ab}\le s-2.
$$
Thus each used row has sum at least $S-s$, since the other two entries in column $j$ total at most two. If all three rows are used this gives $S\le3s/2<2(s-1)$. Exactly two are used. Each has sum at most $s-1$ by applying the cap at an occupied entry of the other row. Hence equality holds and any occupied column in one row must have entry one in the other, in both directions. The limiting profile is exactly a cell neighborhood, proving the claim by compactness.

Call these high-degree vertices good and assign them to their matching cells. Taking $\zeta<1/4$ makes the assignment unique and agrees with the original grid for all typical vertices. No two good vertices in the same row or column are adjacent. Indeed their grid neighborhoods intersect in at least $(s-1)w-o(n)$ vertices (different rows and same column give $s-1$ cells, same row and different columns give $2(s-2)$). After the two errors this still exceeds $B$.

Let $l=o(n)$ count the remaining vertices and $M=o(n^2)$ count missing grid edges among good vertices. With their assigned sizes the good cells still have size $(1+o(1))w$. The completed grid on these $N=n-l$ vertices has booksize at most
$$
 B'=B+O_s(M/n).
$$
Indeed in each allowed cell pair there are $\Omega_s(n^2)$ present edges. Summing over them the two endpoint missing degrees gives $O(nM)$, so some edge has sum $O_s(M/n)$. Every edge in that cell pair has the same codegree in the completion. Its excess over the cap is bounded by the missing-degree sum on this particular edge.

Now (5) and the upper bound on the degrees of the other vertices yield
$$
 \begin{aligned}
 e(G)&\le\alpha(n-l)^2+C\left(h+\lambda l+O_s(M/n)\right)^2-M+(d-\gamma)nl\\
 &\le \alpha n^2+Ch^2-\gamma nl-M+o(nl+M).
 \end{aligned}
$$
The error is zero when $l=M=0$. Comparing with (6) or the assumed lower bound if $K<0$ (which implies $h=O_s(1)$), we find $nl+M=O_s(h+1)=o(n)$. Thus $l=0$ and by integrality the completion already has cap at most $B$. Its existence excludes $K<0$. For $K\ge0$, maximality forces $M=0$. This proves the asserted structure and grid formula.

## 4. Inversion and bounded arithmetic

For $u=o(n^2)$, $u\ge0$, the first cap with maximum edge count at least $m$ gives $\beta(n,m)$, since deleting edges cannot increase booksize. It is at least $\lambda n$ by Edwards. By (6), taking $B=\lceil\lambda n+\sqrt{u/C}+L_s\rceil$ works for a sufficiently large constant $L_s$ (also ensuring $K\ge0$). By (5) and §3 the minimum has $h\ge\sqrt{u/C}$. This proves (1), uniformly on some interval as in §3. Only a bounded number of successive caps starting at $\lceil\lambda n+\sqrt{u/C}\rceil$ need testing.

For clarity, (2)–(3) also require only a bounded number of arithmetic operations for each fixed $s$. Fix the labels, parities and choices for the $a_i$. Writing $k_i=2z_i+\epsilon_i$ gives a quadratic with fixed quadratic part on the integer triangle $z_i\ge0$, $\sum z_i=(K-\sum\epsilon_i)/2$. Skip invalid right hand sides. For a negative definite quadratic part in coordinates $z_1,z_2$, a maximizer lies on the boundary or is a bounded distance from the unrestricted real stationary point. Indeed at an interior integer maximum the two unit steps in either direction give fixed bounds on both derivatives, and the Hessian is fixed and invertible. Otherwise there is a fixed nonzero integer direction with nonnegative quadratic coefficient, by rational approximation for a positive direction or a rational kernel for a singular negative semidefinite form. Maximizing along that line moves an integer maximum to within a bounded number of layers of a side. On these layers and on the boundary the integer maximum of a univariate quadratic is found at endpoints or by rounding its vertex. The bounds depend only on $s$.

## 5. Exact values

When $r=0$ and $4\mid K$, $K\ge0$, the maximum edge count in the cap interval is exactly $\alpha n^2+Ch^2$. The real maximizing construction after (4) has integer entries, since both nonzero deficits equal $K/2$.

There is a simple first step when $3s\mid n$. Write $m_0=\alpha n^2$ and $b_0=\lambda n$. For all sufficiently large such $n$,
$$
 \beta(n,m_0+j)=b_0+1\quad(1\le j\le s-1),\qquad
 \beta(n,m_0+s)\ge b_0+2.
$$
Indeed at cap $b_0+1$ we have $q=n/(3s)$, $r=1$, $K=3$. For the row increments $v_i=x_i-q\mathbf1$, put $t_i=\sum_j v_{ij}=1-k_i$. Since $\sum_i t_i=0$, the edge surplus over $m_0$ equals $\sum_{i<i'}(t_it_{i'}-v_i\cdot v_{i'})$.

If the deficits are $(1,1,1)$, each increment is a difference of two unit vectors, so the surplus is at most $\sum_i\|v_i\|^2/2=3$. For $(3,0,0)$ the first increment has minimum at least $-3$ and the others are unit vectors, giving at most $-3+2\cdot3=3$.

For $(2,1,0)$ write the increments as $x,y,z$ respectively. Then $x=e_j-2e_l$ or $(s-1)e_j-\mathbf1$, $y$ is a difference of two unit vectors and $z$ is a unit vector. Write $R=\max x-\min x$, $p=-\min x$. We have $-x\cdot y\le R$ and $-(x+y)\cdot z\le p+1$. If the first inequality is sharp, $y$ subtracts from a maximum of $x$, so the second bound improves to $p$. Otherwise integrality saves one in the first. The surplus is thus at most $-1+R+p\le s-1$. Equality holds for $x=(s-1)e_1-\mathbf1$, $y=e_2-e_1$, $z=e_3$. This proves the claim by Edwards' bound and edge deletion.

The [finite checks](supporting/booksize/check.py) test small instances of the grid optimizations only.

## Scope

The [stability argument](p7f-edwards-stability.md) is essential for the initial approximation. This draft concerns intervals to the right of individual interior grid densities. It leaves the global function and the case $s=4$ open. The interval widths and starting orders are not explicit. The parameter and grid examples are credited to Erdős, Faudree and Rousseau, *Extremal problems and generalized degrees*, Discrete Mathematics 127 (1994), 139–152, following Bollobás and Nikiforov. Searches of the comparison indexes, arXiv math.CO, GitHub README metadata, Zenodo, DataCite and dissertation records in Crossref and DataCite for variants of booksize, Edwards, density and minimum booksize revealed no matching interval formula. OpenAlex and some Crossref queries were rate limited. These checks do not certify priority.
