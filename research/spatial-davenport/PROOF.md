# Eventual tetrahedral extremality in dimension three

Research draft; not externally reviewed.

Let $B_M^{(d)}$ be the integer points of the closed Euclidean ball of radius $M$ in dimension $d$, and $Q_M^{(d)}=[-M,M]^d\cap\mathbb Z^d$. We write $\mathsf D$ for the maximum length of a minimal zero-sum word (repetitions allowed, no nonempty proper zero subword), and $\mathsf D^{(k)}$ for the maximum with exactly $k$ distinct letters. Put
$$
\Delta_d=\sqrt{(d+1)^{d+1}/d^d}.
$$

**Theorem.** For all sufficiently large integers $M$, every longest minimal zero-sum word over either $B_M^{(3)}$ or $Q_M^{(3)}$ has exactly four distinct letters. In particular
$$
\mathsf D(B_M^{(3)})=\mathsf D^{(4)}(B_M^{(3)})\sim\frac{16}{3\sqrt3}M^3,\qquad
\mathsf D(Q_M^{(3)})=\mathsf D^{(4)}(Q_M^{(3)})\sim16M^3.
$$
After scaling to the unit ball (divide by $M$ or $\sqrt3 M$ respectively), the letters approach a regular tetrahedron on the unit sphere, up to orthogonal transformations, and the four multiplicities are asymptotically equal.

This answers the eventual dimension-three assertion in Girard and Plagne's [2025 ball conjecture, Conjecture 2, p. 7](https://arxiv.org/pdf/2510.20412v1#page=7), [Conjecture 1 in the revision, p. 5](https://arxiv.org/pdf/2510.20412v2#page=5), and the three-dimensional case of the box limit question in [Plagne and Tringali, p. 202](https://www.impan.pl/shop/en/publication/transaction/download/product/91022#page=6). It does not settle the ball assertion for every radius. Lower bounds from [Girard and Plagne, 2025, Theorems 5–8](https://arxiv.org/pdf/2510.20412v1#page=6) are used; see also [their ball paper, Theorems 4–5](https://arxiv.org/pdf/2510.20412v2#page=5) and [box paper, Theorems 3 and 5](https://arxiv.org/pdf/2610.16562#page=3). These previous four-letter asymptotics are distinct from unrestricted upper bounds.

For the cube, the [exact eventual formula and uniqueness proof](CUBE.md) sharpen the asymptotic below. The [TrureTuring fixed-support result](https://www.trureturing.org/research/girard-plagne-2026-box-davenport-limit/) addresses a separate box limit across all dimensions when the support is prescribed to have size $d+1$; it is not used here.

There are two proof dependencies:

1. [*Eventual three-point extremality of the planar disk Davenport constant*](../planar-disk-davenport/PROOF.md), §§1–3 (the **nondegenerate limit theorem** in arbitrary fixed dimension).
2. [*Degenerate limits for spatial disk Davenport words*](CODIMENSION-TWO.md) (the cases of scaled empirical limits supported on a line, including a point mass).

The new step here covers the remaining case of a limit spanning exactly a plane. We prove it in arbitrary codimension-one dimension.

## 1. Limits spanning a hyperplane

**Proposition.** Fix $d\ge 2$. Suppose $M\to\infty$ and minimal zero-sum words of lengths $N$ over $B_M^{(d)}$ have empirical probability measures after scaling by $1/M$ converging weakly to a measure $\mu$ whose support spans a $(d-1)$-dimensional linear space $E$. Then
$$
\limsup N/M^d\le\Delta_{d-1}.
$$

Write $r=d-1$. Suppose along a subsequence $N\ge(\Delta_r+\eta)M^d$ for fixed $\eta>0$. By Steinitz and distinct prefixes, $N=O_d(M^d)$. List the actual distinct letters by decreasing relative frequency and pass to a subsequence so each fixed rank has limiting frequency $p_i$ and limiting scaled vector $z_i$ (pad by zeros). The measure $\nu=\mu-\sum_i p_i\delta_{z_i}$ is nonnegative.

## 2. When all mass lies in frequent letters

Suppose $\nu=0$. Fix a finite list $I$ of positive-frequency ranks whose limit locations positively span $E$. This is possible by full rank within $E$ and zero mean, by compactness of the unit sphere in $E$. Mark $r$ anchors within $I$ whose limits are linearly independent. We will take a larger fixed finite list $J\supset I$ containing all but a small fraction $\delta$ of the total mass. More precisely choose $J$ so the number of unlisted occurrences is at most $\delta N$ for all large $M$. The choice of $\delta$ will use only $\eta$, the upper bound on $N/M^d$, and the original fixed anchors. Write $a_i$ for the actual letters and $m_i$ for their multiplicities on $J$. Let $A$ be the matrix of these columns.

The cone of the listed columns admits a strictly positive linear functional. Otherwise there is a positive circuit, a primitive nonnegative integral relation of minimal support. Any such circuit has length $o(M^d)$: at rank less than $d$ take signed minors on independent coordinate rows, and at rank $d$ all $d$-row minors are $o(M^d)$ because all the scaled columns on the fixed list approach $E$. This contradicts minimality since $m_i\gg N$ on $J$. Thus take a unit normal $h$ with $h\cdot a_i>0$ for every $i\in J$, chosen generically to avoid the finitely many spans of sublists of actual rank at most $r$. Every limit of such $h$ is orthogonal to $E$ since $I$ positively spans $E$ in the limit. Set
$$
H(x)=\sum_{i\in J} x_i (h\cdot a_i),\qquad u_i=\operatorname{proj}_{h^\perp}a_i.
$$
The $r$ projected anchors have inverse norm at most $C/M$ as a basis of $h^\perp$, with $C$ depending only on the chosen anchors.

Choose fixed $\gamma>0$ small, then $\delta>0$ sufficiently small. Start with $(1-\gamma)m$ and correct its projected residual on the $r$ anchors to obtain a real vector $q$ with
$$
\sum q_i u_i=0,\qquad q_i,\ m_i-q_i\gg N\quad(i\in J),\qquad
\sum q_i\ge(\Delta_r+\eta/2)M^d. \tag{1}
$$
Indeed, the residual before correction has norm at most $\delta NM$ by the zero total of the original word, so the corrections are at most $C\delta N$. In particular the anchor capacities $q_i$ are at least $c_* N$ with $c_*>0$ depending only on the original anchors. The other count margins may depend on $J$. As $H(q)>0$ and the projected columns span $h^\perp$, the matrix $A$ has rank $d$.

The lattice $L=A\mathbb Z^J$ has index $D$ in $\mathbb Z^d$, a divisor of every nonzero full minor, with $D=o(M^d)$. We claim
$$
H(q)\ge\frac{D}{\Delta_r M^r}\sum q_i
\ \ge\ (1+\theta)MD,\qquad \theta=\eta/(2\Delta_r)>0. \tag{2}
$$
By the generic choice of $h$, any minimally supported positive relation of the $u_i$ uses exactly $r+1=d$ letters. In fact the corresponding actual linear combination is a positive multiple of $h$, so their actual span must have rank $d$. For each such relation the weighted mean height is
$$
\frac{|\det(a_{i_1},\ldots,a_{i_d})|}
 {|\det(u_{i_2}-u_{i_1},\ldots,u_{i_d}-u_{i_1})|}
\ \ge\ \frac{D}{\Delta_r M^r},
$$
where the denominator uses orthonormal coordinates in $h^\perp$. This identity follows by expanding the two determinants along the height row and an all-ones row respectively, using the same-sign cofactors. The denominator bound follows from Hadamard applied to the scaled columns with $1/\sqrt r$ appended. Decomposing $q$ into nonnegative multiples of minimally supported positive projected relations proves (2); the decomposition follows by successive subtraction until a coordinate vanishes.

Now project all **unlisted** occurrences modulo $L$. They have total zero in $\mathbb Z^d/L$ and split into minimal zero-sum blocks, each of length at most $D$ by distinct prefixes in the finite group. Hence each block has signed height of magnitude at most $MD$. Their total height is $-H(m)\le-H(q)$. Put $\beta=\theta/(4(1+\theta))$. Take blocks of negative height until their negative height first reaches $\beta H(q)$. By (2) the sum $w\in L$ of the chosen blocks satisfies
$$
\beta H(q)\le -h\cdot w\le (1-3\beta)H(q),\qquad \|w\|\le\delta NM.
$$
Choose counts $e$ supported on the $r$ anchors with $\sum e_i u_i=-\operatorname{proj}_{h^\perp}w$. Then $|e_i|\le C\delta N$ and, by positivity of all heights and the anchor capacities,
$$
|H(e)|\le(C\delta/c_*) H(q).
$$
Take $\delta$ small enough that $|e_i|\le(\beta/4)q_i$ and $|H(e)|\le(\beta/4)H(q)$. Thus
$$
v=e+tq,\qquad t=\frac{-h\cdot w-H(e)}{H(q)}
$$
satisfies $Av=-w$ and $v_i,m_i-v_i\gg N$ throughout $J$. All these choices of $\delta$ are independent of later, possibly tiny, positive frequencies in $J$.

Finally, because $w\in L$, the fiber of $A$ over $-w$ contains an integral point, and we may round $v$ within this fiber at cost $o(N)$. Explicitly choose any $d$ independent columns as a basis and for each remaining column take the signed cofactor relation on it and that basis. These integral relations span the real kernel, are independent by their distinct extra coordinates, and have norms $o(M^d)=o(N)$ since every full minor on $J$ is that small. Round the coefficients of the difference from an integral point using these relations. This produces integer counts strictly within the available listed multiplicities, canceling the chosen unlisted blocks. The resulting nonempty proper zero subword is impossible.

## 3. When there is diffuse mass

Suppose $\nu\ne0$. Call all but $o(N)$ letters regular so their scaled distance to $E$ is uniformly $o(1)$, by the assumed weak convergence. We adapt the diffuse tags of the nondegenerate limit proof, controlling the coordinate normal to a slightly tilted copy of $E$.

### 3.1. Blocks

Removing the first $k_M$ distinct letters with $k_M\to\infty$ sufficiently slowly leaves a measure, with denominator still $N$, tending to $\nu$ by diagonal extraction. Each remaining actual type occurs $o(N)$ times. Take $u\in\operatorname{supp}\nu$. If $u\ne0$ complete it to a basis of $E$ by $v_1,\ldots,v_{r-1}$ from $\operatorname{supp}\mu$; if $u=0$ take a basis $v_1,\ldots,v_r$ from that support. Choose disjoint neighborhoods of radius at most $\delta$ around these points with boundaries of zero mass. For sufficiently small fixed $\rho>0$, take $r$ disjoint lists of $\lfloor\rho N\rfloor$ regular occurrences each near $u$ from the remainder, and one regular list of that size near each $v_i$ from the original word.

Pair each $v_i$-list with its own $u$-list and replace each pair by its sum; if one $u$-list remains it stays unpaired. The resulting $r$ lists are tagged blocks $1,\ldots,r$. Choose the pairings so each has maximum actual multiplicity $o(N)$: for a random bijection, two prescribed positions have equal sums with probability $o(1)$ by exposing one tag, so the expected total number of equal pairs within the fixed number of lists is $o(N^2)$. The word remains minimal by expansion. Put all unselected occurrences, including all exceptional letters, in block $0$.

Write $n_j,V_j,b_j=V_j/(Mn_j)$ for the sizes, totals and scaled means of the blocks. All sizes are comparable to $N$, and the new length $N'=\sum n_j$ is at least $(1-r\rho)N$. The vectors $b_1,\ldots,b_r$ are within $2\delta$ of the independent reference vectors
$$
(u+v_1,\ldots,u+v_{r-1},u)\quad\text{or}\quad(v_1,\ldots,v_r)
$$
in $E$. Their reference determinant has absolute value at most one by subtraction and Hadamard. For small fixed $\delta$, $V_1,\ldots,V_r$ therefore span a hyperplane $E_M$ tending to $E$, using regularity. Since $\sum V_j=0$, also $V_0\in E_M$ and $b_0=O(\rho)$. Thus in orthonormal coordinates on $E_M$,
$$
|\det(b_1-b_0,\ldots,b_r-b_0)|\le 1+O(\delta+\rho). \tag{3}
$$
Take the normal coordinate perpendicular to $E_M$. After scaling by $1/M$ **every** regular or paired tag letter has normal coordinate bounded in magnitude by $\xi_M=o(1)$, and each exceptional letter has normal coordinate of magnitude at most one.

### 3.2. Ordering the blocks in chunks

We will obtain orders satisfying both properties below, with all prefixes counted once around their block:

* All sums of prefix positions, except for $o(\prod n_j)$ choices of inputs, have normal coordinate in a common interval of length $(1+o(1))M$.
* Except for $o(\prod n_j)$ inputs, no two distinct inputs have the same sum of prefixes modulo $\mathbb ZV_1+\cdots+\mathbb ZV_r$.

For the first property, choose an integer $L\to\infty$ so slowly that $L=o(N)$ and $L\xi_M\to0$. In each block order its regular letters independently and uniformly at random, treating bundled tags as single regular letters. Cut these orders into length-$L$ chunks and at most one shorter leftover chunk per block. Each chunk has scaled normal sum of magnitude $o(1)$. In block $0$ merge exceptional letters of opposite normal signs repeatedly into single items until the merged exceptional items have a common weak sign; their normal coordinates stay bounded by one in absolute value after scaling. This merging is only for ordering. In each block order the chunks and merged items by choosing normal increments against the running sum, possible since each block has total normal coordinate zero. The normal states at boundaries have range at most the sum of the maximal positive and maximal negative magnitudes, hence $o(1)$ on tagged blocks and $1+o(1)$ on block $0$. Within regular chunks the added oscillation is $o(1)$. Expanding exceptional items loses at most $o(N)$ prefix positions. This proves the first property for any realizations.

We justify the second property with care because the chunk permutation need not be random. Fix a small constant $\epsilon>0$. With probability tending to one, all but $o(N)$ regular positions lie in full chunks in which **every** subinterval of length at least $\sqrt L$ has scaled average within $\epsilon$ of the block mean $b_j$. Indeed, before permutation each such subinterval is a random sample without replacement; the scaled letters have norm at most two and the regular mean differs from $b_j$ by $o(1)$. The failure probability per full chunk is $O_\epsilon(L^2 e^{-c_\epsilon\sqrt L})$ by Hoeffding and a union bound, so the expected fraction of failing positions tends to zero. Mark the positions in failing and leftover chunks, and all exceptional positions.

After any chunk permutation, at a uniform starting position of a block, with probability $1-o(1)$ every interval of length at most a period starting there in either direction has marked density at most $\epsilon$. Here we use the elementary weak maximal inequality on a cyclic word: for $m$ marked positions, at most $O(m/\epsilon)$ starting positions admit such a bad interval. Indeed take one bad interval per bad start, retain disjoint intervals greedily in decreasing length, and triple their lengths around their centers to cover all the selected intervals. The retained lengths sum to at most $m/\epsilon$; endpoints can equivalently be treated as cut positions at the sides of unit cells. Apply this to both directions.

Consequently, for a uniform input, except with probability $o(1)$, every signed increment from it of length $L^{3/4}\le l\le n_j$ is within $O(\epsilon l)$ of its scaled signed mean after division by $M$. The marked portion costs $O(\epsilon l)$, good subintervals cost at most $\epsilon l$ in total, and at most two short good end pieces cost $O(\sqrt L)=o(l)$. For lengths $T\le l<L^{3/4}$, a uniform start lies within $L^{3/4}$ of a chunk boundary or in the exceptional positions with probability $o(1)$. Otherwise all such increments in either direction lie in the same original random chunk. Averaged over the initial random permutations, the expected fraction of starts for which any of these increments fails the $\epsilon l$ estimate is $O_\epsilon(e^{-c_\epsilon T})+o(1)$ by the same sampling bound summed over lengths. This averaging remains valid after reordering: we are counting occurrences at interior positions of chunks, not sampling an order conditioned on its new location.

### 3.3. Prefix collisions and volume

Write $P_j$ for the prefix sums extended periodically by $P_j(t+n_j)=P_j(t)+V_j$. Consider the map
$$
(t_0,\ldots,t_r)\longmapsto\sum P_j(t_j)\pmod{\mathbb ZV_1+\cdots+\mathbb ZV_r},
\qquad 0\le t_j<n_j.
$$
For a collision from a fixed input with another, add periods to the other input until the prefix sums agree in the integer lattice. From their differences $h_j$ subtract the largest of the floors $\lfloor h_j/n_j\rfloor$ in periods simultaneously, using $\sum V_j=0$. Equal floors would give a proper nonempty zero subword by distinctness. Thus $\min h_j<0\le\max h_j$. Compactness and the unique strictly positive relation among the limiting block means give a constant $c>0$ with
$$
\Big\|\sum h_j b_j\Big\|\ge c\max |h_j|
$$
for all such differences and large $M$. Indeed normalize the maximum absolute difference to one and use the uniform independence in §3.1.

At a starting input satisfying the preceding increment estimates, arbitrary signed increments after scaling have error $O(\epsilon|h_j|+T)$, since complete periods give no error. Taking $\epsilon$ small enough forces $\max|h_j|\le C T$. For fixed $T$ any nonzero relation at these lengths must use a tagged block: a nonempty short increment of block $0$ alone cannot be zero. Except for an $o(1)$ fraction of inputs all the relevant windows are interior to their respective regular chunks. For each of the finitely many candidate difference vectors the expected fraction giving a relation there is $o(1)$. Indeed count the same tuples of interior positions **before** the chunk permutation; this count is unchanged. At prescribed original positions expose all but one letter in a nonempty tagged increment. Its required value is determined and its conditional probability is $o(1)$ by the maximum multiplicity and sampling without replacement. This step uses independence of the initial permutations across blocks, not of their later placement.

The expected fraction of colliding inputs is therefore $o(1)+O_\epsilon(e^{-c_\epsilon T})$ for each fixed $T$. First let $M\to\infty$, then $T\to\infty$, to obtain orders with both claimed properties.

Write $D_V=|\det(V_1,\ldots,V_r)|$ in $E_M$. Every relevant coset has an integer representative in the prism over the fundamental parallelepiped of $V_1,\ldots,V_r$ with normal thickness $(1+o(1))M$. Its lattice point count is at most $(1+o(1))M D_V$: place disjoint unit cubes at the representatives and enlarge the prism by a bounded Euclidean distance. The base has all singular values comparable to $MN$, so this enlargement changes its volume by a factor $1+o(1)$. Consequently
$$
(1-o(1))\prod n_j\le (1+o(1))M D_V,\qquad
(1-o(1))N'\le M^d|\det(b_1-b_0,\ldots,b_r-b_0)|.
$$
The second inequality follows by substituting $b_0=-\sum_{j=1}^r(n_j/n_0)b_j$. By (3) and $N'\ge(1-r\rho)N$, taking $\delta,\rho$ sufficiently small in that order gives a contradiction. This proves the proposition.

## 4. Completion in dimension three

Consider first longest words in the ball. By the cited lower bound their lengths are at least $(\Delta_3-o(1))M^3$. For the cube, the lower bound is $(16-o(1))M^3$, and the words lie in a ball of radius $R=\sqrt3 M$ with $\Delta_3 R^3=16M^3$. Thus in both cases the lengths are at least $(\Delta_3-o(1))R^3$ for the relevant ball radius $R$; all upper arguments allow real radii.

On any subsequence take a further weak limit after scaling by $1/R$. A limit supported on a line is excluded by the codimension-two result, since $3<\Delta_3$. A limit spanning exactly a plane is excluded by the proposition, since $\Delta_2<\Delta_3$. The nondegenerate limit theorem therefore applies: eventually there are four distinguished letters forming a primitive positive circuit of length at least the word length plus the number of occurrences outside them. The circuit uses only letters in the original word, **so it is admissible also for the cube**. Maximality forces all occurrences to lie on that circuit. Its length is at most $\Delta_3 R^3$ by the augmented determinant bound, and the limiting geometry and multiplicities follow from the same theorem. This proves the assertions. $\square$
