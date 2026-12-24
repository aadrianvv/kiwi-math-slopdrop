# A linear gain in the edge coefficient for flag pseudomanifolds

Research draft. Proposed proof, pending external review.

**Proposition.** Let $\Delta$ be a flag simplicial $(d-1)$-pseudomanifold without boundary, $d\ge3$. Here we assume purity, two facets at each ridge, and connectivity of the facet adjacency graph across ridges. In particular every flag normal pseudomanifold in this dimension is included. Write $n=f_0$, $e=f_1$. Then
$$
 e\ \ge\ \frac{5(d-1)}4 n-\frac{d^2-1}{2},
 \qquad\text{equivalently}\qquad
 g_2=e-dn+\binom{d+1}{2}\ \ge\ \frac{d-5}4 n+\frac{d+1}2.
$$
The coefficient improvement over $d$ grows linearly in $d$. For flag spheres this is partial progress toward the conjectured $(2d-3)n-2d(d-2)$ lower bound, not the sharp claim. Compare [Chudnovsky–Nevo, Theorem 1.3](https://web.math.princeton.edu/~mchudnov/flagstable.pdf#page=2) and [Novik–Zheng, Theorem 5.1](https://arxiv.org/pdf/2604.16905#page=13), the latter giving in particular $g_2\ge(1/2-o_d(1))n$ for flag normal pseudomanifolds. The proof here does not need the new rigidity theorem for spheres.

**Proof.** The facets form a minimal cycle modulo two: a nonempty subcollection with zero boundary must propagate across every ridge. By [Fogelsanger's rigidity theorem, as proved in Cruickshank–Jackson–Tanigawa, Theorem 3.14](https://arxiv.org/pdf/2204.02503#page=14), the graph is generically rigid in $\mathbb R^d$.

The link of any vertex or edge with $a$ vertices has at least $2(d-a)$ vertices. In fact, choose a facet of the link, of size $d-a$. Across each of its ridges there is an opposite vertex outside this facet. These vertices are distinct: a repetition would give a vertex adjacent to every vertex of the facet, impossible by flagness of the link. For a zero-dimensional link the assertion is the two-facet condition.

More generally suppose the graph is generically rigid in $\mathbb R^r$, with $d\le r\le 2d-2$. Take a row basis of its generic rigidity matrix, indexed by edges $B$, so $|B|=rn-\binom{r+1}{2}$. Every closed neighborhood $N[v]$ contains at least $2d-1\ge r+1$ vertices. The basis edges inside it remain independent on restricting to those vertices, hence there are at most $r|N[v]|-\binom{r+1}{2}$ of them by the dimension of the trivial motions. Each edge belongs to at least $2d-2$ such neighborhoods, counting its endpoints and the vertices of its link. Summing gives
$$
 (2d-2)\left(rn-\binom{r+1}{2}\right)
 \le \sum_v \left(r(\deg v+1)-\binom{r+1}{2}\right)
 =2re-\binom r2 n.
$$
Therefore
$$
 e\ge\left(d-1+\frac{r-1}4\right)n-\frac{(d-1)(r+1)}2.
$$
Setting $r=d$ proves the proposition.

For $\mathbb F_2$-homology spheres, [the iterated rigidity result](ITERATION.md) allows $r=d+\lfloor\log_2(d-1)\rfloor-1$ for $d\ge5$, adding $(r-d)(n-2d+2)/4$ to the first bound.