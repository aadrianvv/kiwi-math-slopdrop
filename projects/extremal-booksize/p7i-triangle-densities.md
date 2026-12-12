# Three triangle densities at the Edwards book threshold

Research draft. Write $b(G)$ for the largest number of triangles through one edge and $t(G)$ for the total number of triangles. The book problem of Erdős (1962) and Bollobás–Erdős (1975) led to the theorem of Edwards (1977, unpublished) and Khadžiivanov–Nikiforov (1979) that more than $n^2/4$ edges force $b(G)>n/6$. We propose a gap theorem at this threshold.

**Theorem.** For graphs with $e(G)\ge\lfloor n^2/4\rfloor$, at least one triangle and $b(G)\le(1/6+o(1))n$, the only possible limit points of $t(G)/n^3$ are
$$
 \frac4{432},\quad\frac5{432},\quad\frac6{432}.
$$
Along any subsequence converging to the first or second value the graph differs by $o(n^2)$ edges from an equitable blow-up of the triangular prism or of the complement of the icosahedron, respectively. All three values occur, even with more than $n^2/4$ edges.

**Exact version.** If $6\mid n$, $e(G)\ge n^2/4$, $b(G)\le n/6$ and $t(G)>0$, then either every edge lies in $n/6$ triangles, or $G$ is one of the first two balanced blow-ups. In particular this gives the full classification when $n\equiv6\pmod{12}$, when only the prism occurs. The case with every edge in exactly $n/6$ triangles belongs to the literature on [edge-regular graphs](https://zbmath.org/6172670). The subsequent [boundary argument](supporting/regular/BOUNDARY.md) proposes the remaining classification, and the [stability proof](p7f-edwards-stability.md) handles the largest limiting triangle density.

## 1. Reduction to equality

We use the agreement argument given in [Li, Liu and Ning, Appendix A](https://arxiv.org/abs/2609.20225v2). On each edge $xy$ write $c_{xy}$ for the number of common neighbors and $r_{xy}$ for the number of common nonneighbors. Every vertex agrees in its adjacency to some pair of any triangle, so on its three edges $\sum(c_{xy}+r_{xy})\ge n$. Thus, with $m=e(G)$,
$$
 nt\le\sum_{xy\in E} c_{xy}(c_{xy}+r_{xy})
 \le b\left(6t+nm-\sum_x d_x^2\right).
$$
Here $r_{xy}=n-d_x-d_y+c_{xy}$. In the exact case Cauchy–Schwarz forces $m=n^2/4$, regularity of degree $n/2$, and equality throughout. Thus all positive edge codegrees are $n/6$. Every vertex sees one or two vertices of every triangle, since zero or three gives strict inequality. In particular neighborhoods and nonneighborhoods are triangle-free.

For the asymptotic theorem take a cut-convergent subsequence with graphon limit $W$ by the classical graph limit compactness theorem. Since $t>0$, $b>0$. The displayed inequality gives $\sum d_x^2\le nm+o(n^3)$ (if $6b<n$ the excess term is nonpositive). Hence $m=n^2/4+o(n^2)$ and $W$ has degree $1/2$ almost everywhere, by convergence of edge and two-edge path densities. In the limit
$$
 c(x,y)=\int W(x,z)W(y,z)\,dz \le 1/6
 \quad\text{on almost every pair with } W(x,y)>0.
$$
Indeed the integral of $W(x,y)c(x,y)^j$ counts homomorphisms from the book of $j$ triangles, and is at most $(1/6)^j$ for each fixed $j$. For regular $W$ the common nonneighbor integral equals $c$. The first inequality above passes to the limit by homomorphism density convergence. After normalization by $n^4$ it says
$$
 \frac16\int Wc\le\int Wc^2.
$$
Thus the codegree is either zero or $1/6$ almost everywhere on edges. The agreement inequality is also tight, so almost surely a further vertex sees one or two members of a sampled triangle in the graphon random graph. This means both $K_4$ and the induced triangle plus isolated vertex have density zero.

We exclude a triangle-free limit directly. Such a regular graphon is balanced complete bipartite, since endpoints of almost every sampled edge have disjoint supports of degree $1/2$, hence complementary indicator rows. The neighborhood and nonneighborhood of a typical vertex then form a balanced bipartition (the neighborhood is independent, and regularity forces the rest). The finite graphs are consequently $o(n^2)$ edits from balanced complete bipartite. Here and below cut convergence to a finite zero-one step graphon gives this edit conclusion. After relabeling, on each step rectangle the absolute error integral equals the absolute integral of the error. Assign each finite vertex independently to a part according to its interval's overlap fractions. The expected error is $o(n^2)$, and sizes concentrate within $o(n)$, so an adjustment of $o(n)$ vertices suffices.

In this near-bipartite case take the typical vertices of each side, missing at most $o(n)$ neighbors in the opposite side, losing $o(n)$ vertices in all. For any vertex of degree at least $.4n$, having typical neighbors on both sides would limit its neighbors on each side to $n/6+o(n)$ by the book bound. Hence it has typical neighbors on only one side, at least $.4n-o(n)$ there. Two vertices of this kind using the same side cannot be adjacent, since their common neighborhood then exceeds $.29n$. The high-degree subgraph is bipartite. For $r=o(n)$ vertices of smaller degree this gives $m\le(n-r)^2/4+.4nr$, impossible for $r>0$. For $r=0$ there is no triangle, also impossible.

## 2. A zero-codegree edge forces uniform complementary classes

Work simultaneously in the finite graph with normalized counting measure and in the limiting graphon. Write $a=1/6$. Equalities of sets and rows are understood up to null sets. In the graphon case take all assertions for almost every sampled point or tuple, by Fubini. A zero-codegree edge has complementary indicator rows by degree $1/2$. Suppose such edges have positive mass, as otherwise $t/n^3$ (or its limit) equals $1/72$.

Choose such an edge $xy$ whose two row classes have positive measure. This is possible since at almost every endpoint of a positive mass of zero-codegree edges the complementary row has positive measure, and this holds at both endpoints. Put $A=N(x)$ and $B=N(y)$, of measure $3a$ each. The two sets are triangle-free. Vertices of $A$ either have degree zero inside $A$ (the twins of $y$), or have degree $a$ there, by the codegree rule on edges to $x$. Likewise in $B$. Integrating the cross degrees from the two sides shows that the two isolated classes have the same measure $l$. Delete them to obtain $A',B'$, each of measure $3a-l$, internally $a$-regular. We have $l<3a$ since triangles exist. Every remaining vertex has cross degree $2a-l$ to the opposite remaining set.

Fix a typical $u\in A'$. Count the integral of codegrees on its edges to $B'$, splitting their common neighbors by side. The $A'$ contribution is $a(a-l)$, since each internal edge at $u$ has codegree $a$ (it sees the isolated class of $B$ of positive measure), entirely in $B$, including measure $l$ in the deleted class. For the $B'$ contribution, the nonneighbor weight $1-W(u,\cdot)$ has integral $a$ on $B'$. Each edge $vw$ in $B'$ forms a triangle with any member of the deleted class in $A$. As that member misses $u$, triangle domination gives
$$
 \int_{B'^2} W(v,w)(1-W(u,v))(1-W(u,w))\,dv\,dw=0.
$$
By expansion and internal regularity the contribution is
$$
 \int_{B'^2} W(v,w)W(u,v)W(u,w)\,dv\,dw
 = a(3a-l)-2a^2=a(a-l).
$$
Thus the total $2a(a-l)$ shows that the mass of zero-codegree neighbors of $u$ is $(2a-l)-2(a-l)=l$. The same holds on the other side and directly in the deleted classes. This computation permits fractional rows throughout, using the displayed integral for the independent nonneighbors.

Consequently almost every row is an indicator and its complementary row class has positive mass. Adjacency to a positive-mass row class is constant across the class for almost every vertex, by symmetry and Fubini, simultaneously since there are at most countably many such classes. Thus the whole complementary class is joined and its mass is exactly $l$. Applying this also to the complementary class, every row class has mass $l$. The classes are independent by $K_4$-freeness. The graph is therefore a balanced blow-up of a finite graph consisting of complementary pairs of independent classes. Within each pair the classes are completely joined. Between any two pairs the edges constitute a perfect matching of the classes, by complementarity and symmetry. Edges between distinct pairs have positive codegree, since the complementary class is unique.

## 3. The signed quotient

There are $p=1/(2l)$ pairs. The positive codegree in class units is the integer $r=a/l$, so $p=3r$. Label the members of each pair by signs and form a symmetric $p\times p$ matrix $S$ with zero diagonal and entry $+1$ for a parallel matching, $-1$ for a crossed matching. For each pair of indices $i,j$, exactly $r$ third indices $k$ satisfy $S_{ij}S_{jk}S_{ki}=1$, by counting common neighbors. Thus
$$
 S^2=(3r-1)I+(2-r)S.
$$
The discriminant is $r^2+8r=(r+4)^2-16$. If nonsquare, the two roots must have equal multiplicity, so trace zero forces $r=2$. If square, factoring the difference of squares gives $r=1$ as the only positive possibility.

Switch signs within pairs so the first row is positive off its diagonal. The positive graph on the remaining $3r-1$ indices is $r$-regular by the third-index rule. For $r=1$ it is an edge, yielding the prism. For $r=2$ it is a five-cycle, yielding the complement of the icosahedron. For clarity, in the complement the first pair gives the two poles and the other two sets of five signs give pentagons (steps of two in the original five-cycle), with each ring vertex joined across to the two consecutive ring vertices at offsets $\pm1$ in the original cycle. Conversely these two sign patterns satisfy the rule directly. The fraction of edges within complementary pairs is $l/(3a)=1/(3r)$, so the resulting triangle densities are $(1-1/(3r))/72$, as asserted.

For completeness the parity restriction in the all-positive case follows by fixing a triangle $uvw$ and putting $Y_u$ equal to the vertices adjacent only to $u$ among the three, and $X_u=N(v)\cap N(w)$, cyclically. These six sets partition the vertices and have size $\beta=n/6$ each. Every $Y_u$ vertex sees all of $X_u$ by domination of every triangle on $vw$. It also sees $\beta$ neighbors of $u$ by the all-positive assumption, leaving $\beta$ neighbors in $Y_v\cup Y_w$. Thus the three pairwise counts between the $Y$ sets sum to $3\beta^2/2$, forcing $\beta$ even.

The third density occurs for balanced blow-ups of $K_3\otimes K_4$ (adjacent in both different rows and different columns). In each of the three base graphs, increasing the sizes of the three classes of one triangle by one gives examples with $e(G)=\lfloor n^2/4\rfloor+1$ and the same limiting densities. Indeed the three new vertices add $3N/2+3$ edges for initial order $N$, and the booksize increases by at most one since there is no $K_4$.

The [finite check](supporting/books/check.py) enumerates all normalized sign patterns for $r=1,2$ and verifies the counts and triangle enlargements for all three examples. It does not check the limiting argument.

## Context and limitations

The 1970s threshold and the classical counting inequality are reviewed in [Li, Liu and Ning, §§1, 3 and Appendix A](https://arxiv.org/abs/2609.20225v2). Their Proposition 3.3 gives the zero-or-full codegree condition for equality in a spectral strengthening. The parity argument above follows their Lemma 3.5. The parity restriction itself is older, see [Coolsaet, Johnson, Roblee and Smotzer (2012), p. 413, Lemma 1](https://combinatorialpress.com/article/ars/Volume%20105/volume-105-paper-41.pdf), which credits [Roblee and Smotzer (2004)](https://doi.org/10.1016/j.ejc.2004.01.001). In their edge-regular notation $d=3\beta$, $\lambda=\beta$ and $n=3(d-\lambda)$. Their Examples 3.7–3.11 and Proposition 3.13 give the constructions, and Table 2 reports small orders. [Chen, Ma and Wang](https://arxiv.org/abs/2605.02652) prove an exact minimum-triangle result near this threshold. The proposed new result is the gap and classification away from the top triangle count, using elementary double-counting, a signed quotient and classical dense graph limits. It uses no 2026 input for the proofs of the gap or classification.

Searches of 2026 arXiv math.CO titles, GitHub README metadata, Zenodo, DataCite and the two comparison indexes for combinations of booksize, tight graphs, Edwards, the spectral Erdős book theorem and its identifier gave no match for this classification. OpenAlex rate limited queries. The older literature, notably [Khadžiivanov (1991)](https://zbmath.org/721637), was not fully inspected. Priority is not established.
