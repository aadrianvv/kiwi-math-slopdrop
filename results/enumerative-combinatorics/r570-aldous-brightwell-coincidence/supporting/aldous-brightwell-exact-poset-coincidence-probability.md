# The exact Aldous–Brightwell coincidence probability for two random planar orders

Research draft, 18 December 2026. Form a random partial order on \([n]\) by intersecting two independent uniform linear orders. Equivalently use the coordinate order of \(n\) independently uniform labeled points in the unit square. This is not the uniform distribution on the distinct dimension-two posets. Let \(p_n\) be the probability that two independent such partial orders are identical on their common labeled ground set. Then
\[
                        \boxed{p_n\sim \frac{3e}{(n!)^2}.}
 \tag{1}
\]
This answers [Aldous–Brightwell's May 2001 Subproblem 4, §0.5](https://www.stat.berkeley.edu/~aldous/Research/OP/substructures_posets.pdf#page=5), including their proposed exponential constant \(\beta=1\) and the precise multiplicative constant. They had \(p_n\le(n+1)3^n/(n!)^2\). It does **not** show existence of their different main limit for the size of the largest coincident subset. We obtain the upper bound on that size anticipated in their §0.5 as a consequence.

Prior inputs are Gallai's modular decomposition and orientation theorems, in [Klavík–Kratochvíl–Krawczyk–Walczak §§3–4, Theorems 3–6, arXiv:1204.6391](https://arxiv.org/pdf/1204.6391#page=6), and the known enumeration of simple permutations ([Albert–Atkinson–Klazar 2003](https://arxiv.org/abs/math/0304213); an elementary proof of its needed leading term is also below). Neither result gives the weighted coincidence asymptotic by itself. Targeted searches for the exact Aldous–Brightwell subproblem, balanced four orders and expected realizer counts, including the Davis/Kiwi catalogues, did not locate (1); search is not a priority certification.

## 1. The orientation weight and decomposition

Given the partial order \(P\), orient its incomparability graph transitively in a direction \(Q\). Here a transitive orientation is a strict partial order whose comparable pairs are exactly the graph edges. Then \(P\cup Q\) and \(P\cup Q^{\mathrm{op}}\) are total orders: their complete orientations cannot have a directed triangle, since two consecutive arrows of any such triangle would come from the same transitive relation \(P\), \(Q\), or \(Q^{\mathrm{op}}\), forcing the third arrow to have the opposite direction. Their intersection is \(P\). Conversely, any ordered pair of total orders with intersection \(P\) transitively orients the incomparable pairs in the first order. Indeed if two consecutive such arrows are both forward in the first order they are both reversed in the second, so their first and last endpoints are incomparable and the third arrow is present in \(Q\). These are inverse constructions.

Relabel the first order as the natural order; its second order is an independent uniform permutation \(\pi\). The incomparability graph becomes the inversion graph \(G_\pi\). Write \(r(G)\) for the number of its transitive orientations, and set \(a_n=\sum_{\pi\in S_n}r(G_\pi)\) with \(a_1=1\). Conditional on the first pair of total orders, there are exactly \(r(G_\pi)\) ordered pairs representing the same \(P\). This gives
\[
                 (n!)^2 p_n=a_n/n! .
 \tag{2}
\]

For a graph \(G\), a module is a set to which each outside vertex is either complete or anticomplete. Strong modules are those not overlapping another module; they form a tree. At any nonleaf node, the quotient on its maximal proper strong children is either empty (parallel), complete (series), or prime (no proper nonsingleton modules). Gallai's theorem factors the count of transitive orientations into a product over the quotients: empty contributes 1, complete of size \(k\) contributes \(k!\), prime contributes 2. This uses the canonical strong-module tree. In particular any transitive orientation is uniform on edges between adjacent strong siblings.

Here the strong children at the root are consecutive blocks in **both** orders defining the permutation. To see this without assuming interval decomposability, orient inversion edges by the first linear order. That orientation is transitive because every directed inversion pair is reversed in the second order; two consecutive inversion arrows force a third inversion. Orient the complementary, noninversion edges by the first order as well; these are precisely the comparable pairs of the intersection and are transitive. The strong modules of a graph and its complement are identical, by the definition of module. For each two distinct siblings, uniformity in the applicable graph (inversion or complement) therefore puts the whole of one sibling before the whole of the other in the first order. The same block separation holds in the second order, reversed exactly for inversion-adjacent siblings. Thus the children are intervals in both orders, and the argument applies at each node after restriction.

Consequently, the ordered sequence of sizes of the \(k\) root blocks, their standardized child permutations, and the permutation of relative block values determine \(\pi\). At a parallel root that skeleton is increasing, at a series root it is decreasing, and at a prime root it is simple: any proper nonsingleton common interval of the skeleton would give a module of its quotient graph. Conversely a simple permutation of length at least four has prime inversion graph: otherwise some strong block in both orders would be a proper nonsingleton interval, or all blocks would be singletons with empty or complete quotient, making the permutation monotone. Both alternatives contradict simplicity. There is no prime graph on two or three vertices in this decomposition.

Every inflation of a prime skeleton by nonempty child permutations indeed has the prescribed root children. A module intersecting at least two inflated blocks projects to a module of the prime quotient, and thus intersects all blocks. If it then missed any vertex of a block, that outside vertex would have both a neighbor and a nonneighbor among the module's points in other blocks, since a prime quotient of size at least four has no isolated or universal vertex. This is impossible. Therefore the blocks are exactly the maximal proper strong modules. At an empty root the children are the connected components; at a complete root they are the complement-connected components. In particular, when all blocks are of size one or two, the permitted size-two child at a parallel node is \(21\), of orientation weight 2; at a series node it is \(12\), of orientation weight 1. At a prime node either is allowed, of combined weight \(1+2=3\).

## 2. Uniform factorial bound

Suppress all restrictions on child permutations. There is at most one parallel skeleton, one series skeleton, and at most \(k!\) prime skeletons. Summing their quotient weights is at most \(4k!\). Hence for \(n\ge2\)
\[
 a_n\le\sum_{k=2}^n4k!
       \sum_{\substack{n_1+\cdots+n_k=n\\n_i\ge1}}\prod_i a_{n_i}.
 \tag{3}
\]
We use the following elementary factorial convolution: for \(m\ge r\ge1\),
\[
 \sum_{u_1+\cdots+u_r=m,\ u_i\ge1}\prod_i(u_i+1)!
                       \le 10^{r-1}(m-r+2)! .
 \tag{4}
\]
For \(r=1\) this is equality. For two parts of total \(J\), divide the sum by \(J!\) and write it as \((J+2)(J+1)\sum_{v=2}^{J}\binom{J+2}{v}^{-1}\). The two endpoint terms total at most four. The remaining \(J-3\) terms, if any, are each at most \(6/J\). Thus the result is at most ten. Inductively sum the first part \(u\) against the bound \(10^{r-2}(m-u-r+3)!\) for the others, and apply the two-part estimate at \(J=m-r+2\).

Let \(B=z+\sum_{k\ge2}4k!B^k=\sum b_nz^n\) formally. It majorizes (3) coefficientwise. Formal Lagrange inversion gives, for \(n\ge2\),
\[
 \frac{b_n}{n!}=\frac1{n\,n!}\sum_{r=1}^{n-1}\binom{n+r-1}{r}4^r
     \sum_{u_1+\cdots+u_r=n-1,\ u_i\ge1}\prod_i(u_i+1)! .
\]
By (4), the inner sum is at most \(10^{r-1}(n-r+1)!\). The remaining normalized factorial ratio satisfies
\[
 \frac1{n\,n!}\binom{n+r-1}{r}(n-r+1)!
   =\frac{1}{r!}\prod_{j=1}^{r-1}\frac{n+j}{n+1-j}
   \le\frac{4^{r-1}}{r!}.
\]
For \(r=1\) the product is empty; for \(r\ge2\) each factor decreases in \(n\), and the product at \(n=r-1\) is \(\binom{2r-2}{r-1}\). Summing over \(r\) bounds \(a_n/n!\) by an absolute constant \(K\), since \(\sum_{r\ge1}4^r10^{r-1}4^{r-1}/r!<\infty\). This already proves the exponential answer \(\beta=1\), independently of the next asymptotic.

## 3. The only contributing root decorations have size one or two

Let the root arity be \(k\ge2\), let \(r\) be the number of its children of size at least two, and put \(h=n-k-r\). A child of size at least three occurs exactly when \(h\ge1\), in which case \(r\ge1\) and \(k\ge\max(r,2)\). Bound the contribution at these \(k,r,h\) using (3), the uniform \(a_j\le K j!\) for the nonsingleton children, and (4) on their deficits \(u_i=n_i-1\), totaling \(r+h\). After division by \(n!\), the result is at most
\[
 \frac{4 k!}{n!}\binom{k}{r}K^r10^{r-1}(h+2)!
 \ \le\ \frac{4K^r10^{r-1}}{r!}
       \left(\frac{k}{n}\right)^r
       \frac{(h+2)(h+1)}{\binom{n-r}{h}}.
 \tag{5}
\]
Indeed \(n!/k!=(n)_{\underline{r+h}}\), \(k_{\underline r}/n_{\underline r}\le(k/n)^r\), and \(k=n-r-h\).

For completeness the sum of the last two factors over all \(h\ge1\) permitted at fixed \(r\) is \(O(1/n)\), uniformly even for growing \(r\). Let \(N=n-r\ge n/2\), so \(k=N-h\ge2\). For \(1\le h\le3\) use \(\binom Nh\asymp N^h\); their total is \(O(1/N)\). For \(4\le h\le N-4\), \(\binom Nh\ge\binom N4\), the numerator is \(O(N^2)\), and there are at most \(N\) terms, again giving \(O(1/N)\). If \(k=3\) the denominator is \(\binom N3\), giving \(O(1/N)\). If \(k=2\) the weight \((2/n)^r\le2/n\) offsets the \(O(1)\) quotient with denominator \(\binom N2\). There are no \(k=0,1\) terms. These estimates cover all large \(N\); bounded \(N\) is irrelevant to the uniform asymptotic. Summing (5) over \(r\) costs \(O(n^{-1}\sum_{r\ge1}(10K)^r/r!)=o(1)\). Thus all larger direct children have vanishing total normalized weight.

Now let \(h=0\), so \(k=n-r\) and every nonsingleton direct child has size two. Let \(s_k\) be the number of simple permutations of length \(k\ge4\), and set \(s_2=s_3=0\) in the following prime-root count. By §1 the exact three contributions before division by \(n!\) are
\[
 \begin{array}{c|c}
 \text{prime}&2s_k\binom{k}{r}3^r\\
 \text{series}&k!\binom{k}{r}\\
 \text{parallel}&\binom{k}{r}2^r.
 \end{array}
 \tag{6}
\]
The size-two orientations 1 and 2 and the restrictions at series/parallel roots matter here. In particular, treating a skew child of a skew root as independently admissible would overcount.

The simple-permutation estimate is \(s_k/k!\to e^{-2}\). One proof in this normalization: for uniform \(\pi\), count the adjacent position pairs with consecutive values. For every fixed \(j\), the disjoint ordered \(j\)-tuples of position edges number \(k^j+O_j(k^{j-1})\); there are \(k^j+O_j(k^{j-1})\) choices of disjoint unordered adjacent value pairs, and \(2^j\) orders within them, against a denominator \((k)_{\underline{2j}}\). A tuple of position edges with \(l<j\) runs uses \(j+l\) positions and has at most \((2k)^l\) assignments (a run of adjacent distinct consecutive values must be monotone). There are \(O_j(k^l)\) such tuples; their total contribution vanishes. Hence the factorial moments converge to \(2^j\), and Bonferroni gives probability \(e^{-2}+o(1)\) of no length-two interval. The expected count of intervals of sizes \(3,\ldots,k-1\) is \(\sum_{\ell=3}^{k-1}(k-\ell+1)^2/\binom{k}{\ell}=O(1/k)\): treat \(\ell=3,k-1,k-2,k-3\) individually and use \(\binom{k}{4}\) for the others. This proves the estimate.

For each fixed \(r\), \(\binom{k}{r}k!/n!\to1/r!\) as \(n\to\infty\) and is always at most \(1/r!\), by the falling-factorial ratio at \(k=n-r\). In (6) the prime term divided by \(n!\) is dominated by \(2\cdot3^r/r!\) and tends to \(2e^{-2}3^r/r!\). The series term is dominated by \(1/r!\) and tends to that value. The parallel term is bounded by \(2^r/r!\) and tends to zero, due to its extra \(1/k!\). Extend all sequences by zero outside \(r\le k\). Summation by dominated convergence, together with (5), proves
\[
                      a_n/n!\longrightarrow 2e^{-2}e^3+e=3e.
\]
Equation (2) proves (1). As a numerical diagnostic only, for \(n=1,\ldots,6\) exact direct enumeration gives \(a_n=1,3,15,99,771,6693\). One can reproduce this by encoding each linear order as a bitmask on ordered pairs, histogramming the intersections of all ordered pairs of masks, and summing the squares of the histogram counts; the result is \(n! a_n\). These small values are not proof inputs.

## 4. Consequence for the largest coincident labeled subset, not a limit theorem

For \(X_n\) the largest coincident subset size on \([n]\), counting coincident \(m\)-subsets gives
\(\mathbb E\binom{X_n}{m}\le\binom nm p_m\). Convexity on the integers and piecewise linear interpolation give \(\binom{\lfloor\mathbb EX_n\rfloor}{m}\le\binom nm p_m\). A direct first-moment bound with \(m\sim(e+\delta)n^{1/3}\), (1) and Stirling first gives \(\mathbb EX_n=O(n^{1/3})\); the tail above such \(m\) is exponentially small in \(m\). Along a subsequence where \(\mathbb EX_n/n^{1/3}\to c_0>0\), take \(m\sim u c_0 n^{1/3}\) for any \(0<u<1\) in the displayed convexity bound, use \(\binom nm\le n^m/m!\), and apply Stirling to obtain
\[
                c_0\le e\,u^{-2/3}(1-u)^{(1-u)/(3u)} .
\]
The minimum occurs at the unique \(u_*\in(0,1)\) satisfying \(-\log(1-u_*)=3u_*\), giving \(\limsup_n n^{-1/3}\mathbb EX_n\le e^{u_*}u_*^{-2/3}\simeq2.66816\), the upper bound Aldous–Brightwell anticipated from \(\beta=1\). The same upper bound holds in probability: deletion of coordinate label \(i\)'s independent four-coordinate input changes the maximum by at most one, with a nonzero change possible only for \(i\) in any fixed maximizing subset. Hence the sum of squared deletion changes is at most \(X_n\); variance tensorization conditional on all other inputs gives \(\operatorname{Var}(X_n)\le\mathbb EX_n\). This consequence does not identify a limit for \(\mathbb EX_n/n^{1/3}\).
