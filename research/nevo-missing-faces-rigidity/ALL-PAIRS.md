# Even allowing the marked pair to be chosen afterwards

Research draft. Proposed companion to [the missing triangle counterexample](MISSING-TRIANGLE.md), pending external review.

The following strengthens the negative answer to [Novik–Zheng, Conjecture 4.6](https://arxiv.org/pdf/2106.09284#page=9) without resolving Conjectures 4.4 or 4.2. In the same dimension $d=5$ and order $k=3$ there is a missing triangle $G$ such that **none** of its three pairs works.

Use vertices $0,\dots,11$ given by the rows
$$
 \begin{pmatrix}
 2&0&0&0&0\\0&2&0&0&0\\-2&-2&0&0&0\\
 1&1&-1&2&1\\-1&0&-2&-3&1\\0&-1&3&1&1\\
 0&1&1&1&2\\-1&-1&-1&0&2\\1&0&0&-1&2\\
 -1&1&2&-2&-2\\-1&-2&2&4&-2\\2&1&-4&-2&-2
 \end{pmatrix}.
$$
These rows are permuted in four consecutive triples by simultaneously applying $(x,y)\mapsto(-y,x-y)$ to the first and second coordinate pairs, with the fifth coordinate fixed. The triangle $G=012$ is missing. On adding it, the augmented stress space has dimension one, with $\lambda_{012}$ nonzero for a nonzero stress and
$$
 \lambda_{015}=\lambda_{123}=\lambda_{024}
 =\frac{28637820}{9950231371}\lambda_{012}.
$$
All three triples on the left were already faces. In particular the unwanted positive sign occurs at an original extension of every pair of $G$.

Here are the complete finite checks, with [exact rational replay](check_all_pairs.py).

1. Prepend a ones column to obtain a rank-six matrix $A$. For each of the $\binom{12}5$ choices of five rows of rank five, evaluate a generator of their right kernel on all rows. Retain a choice exactly when these values are weakly of one sign. Every facet contains five affinely independent points, so this exhausts the facets. Each retained choice gives exactly five zeros, with 60 facets in all. The intersection of facet labels incident to any given label is that singleton; thus all labels are distinct vertices. Reading off the subfaces gives the three edges of $012$, but not that triangle, and the three displayed original triangles.
2. Choose columns of a $12\times6$ matrix $Y$ forming a basis of $\ker A^{\mathsf T}$. As in the [nine-vertex proof](MISSING-TRIANGLE.md), modulo the augmented coordinate forms the vertex variables become the twelve linear forms given by the rows of $Y$. For every nondecreasing triple of labels (including repetitions) that is contained in no listed facet and is not $012$, put the coefficients of the corresponding cubic product in a row. These are all the monomial support constraints in degree three. The matrix has 91 rows and 56 columns and rank 55. Evaluating a generator of its right kernel on the four indicated cubics gives the exact ratios above by ordinary row reduction. This proves the claim.