# Exact degeneracy budget for simple rank-two Gale data

This is a sufficient condition for the full $3^d$ inequality, not a resolution for arbitrary rank-two data. Count individual facets, **not** antipodal pairs of facets.

Let $P$ be a centrally symmetric $d$-polytope, $d\ge3$, all of whose proper faces of dimension at most $d-2$ are simplices. Write $m=\lfloor(d-1)/2\rfloor$. The generalized face-fan $h$-polynomial satisfies
\[
 s(P)=h_P(2)-\sum_{F\ {\rm facet}}(g_F(2)-1).
\]
Here $g_F$ is the ordinary $g$-polynomial of the simplicial $(d-1)$-polytope $F$. This is the generalized $h$ recursion in [A'Campo-Neuen, pp. 3–4](https://arxiv.org/pdf/math/0301303#page=3). The stronger part of her Theorem 4.2 gives palindromicity and unimodality of $h_P(t)-(1+t)^d$ with nonnegative coefficients. Its first interior coefficient equals $f_0(P)-2d$, so
\[
 s(P)\ge3^d+(f_0(P)-2d)(2^d-2)-\sum_{F\ {\rm facet}}(g_F(2)-1).       \tag{1}
\]
Independently, by the necessity part of the [simplicial $g$-theorem, Stanley (1980)](https://klein.mit.edu/~rstan/pubs/pubfiles/46.pdf), $g(F)$ is an M-sequence with $g_1(F)=f_0(F)-d$. In particular $g_i(F)$ is at most the number of degree-$i$ monomials in $f_0(F)-d$ variables.

Suppose $P$ has $n=d+2$ antipodal vertex pairs, with a rank-two linear Gale matrix $A$ whose columns are nonzero and pairwise nonparallel. Then the proper-face hypothesis holds: in $P^\circ\simeq[-1,1]^n\cap\ker A$, a positive-dimensional proper face must have at least three free coordinates, hence its active coordinate count is its codimension. This forces its dual face to be a simplex. Every facet of $P$ has at most $n$ vertices by central symmetry. In the box, every vertex has $0,1$ or $2$ free coordinates; these correspond exactly to facets of $P$ with $d+2,d+1,d$ vertices, since all the coordinate slabs are essential.

Let $N_0,N_1$ count box-section vertices with respectively zero and one free coordinates. A facet with $d+1$ vertices has $g_i\le1$ for $i\ge1$, and a facet with $d+2$ vertices has $g_i\le i+1$. Thus (1) proves $s(P)\ge3^d$ whenever
\[
 \boxed{\qquad (2^{m+1}-2)N_1 + m2^{m+1}N_0\le 4(2^d-2).\qquad}          \tag{2}
\]
This permits simultaneous degeneracies up to an exponential threshold, for instance any total of at most $\lfloor4(2^d-2)/(m2^{m+1})\rfloor$ nonsimple vertices. No generic perturbation preserving vertex counts is assumed.

For a box description with redundant pairs of coordinate inequalities, first discard the redundant inequalities on the actual $d$-space, maintaining one pair for each pair of opposite facets. Such a deletion reduces the number of pairs to at most $d+1$. Its exact bound follows from the one-equation cube result [Kitamura, Lemma 4.1](https://github.com/KitaKen1/kalai-three-pow-five) or [Wu–Peng, Theorem 1.1](https://hexagonmath.org/pdf/2611.01416v1). A zero Gale column is a direct interval product factor and can instead be removed before applying the criterion in the reduced dimension. If some nonzero defining columns are parallel, use the [separate compression theorem](kalai-parallel-compression.md) first: (2) applies individually to each resulting rank-two ordinary section after rescaling its box and removing redundancy. It is sufficient that **each** such section either meets its own budget or is already known by another case. No inference from a single count in the original parallel presentation is made.
