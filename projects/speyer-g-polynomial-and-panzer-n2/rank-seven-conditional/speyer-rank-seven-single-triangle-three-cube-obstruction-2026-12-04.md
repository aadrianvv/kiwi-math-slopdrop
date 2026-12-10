# The three points of a unique triangle cannot all have affine cubes

4 December 2026. Working proof in binary rank at most eight. In rank seven it lets the quintic proof choose a mark that eliminates the entire affine-cube loss type, and sometimes both loss types.

Let $`P`$ be a simple binary matroid of rank $`r\le8`$ with exactly one triangle, $`T=\{p_1,p_2,p_3\}`$. An affine cube through $`p_i`$ means a restriction isomorphic to $`\mathrm{AG}(3,2)`$ containing that point; a punctured cube is the same with a different vertex omitted (the Fano dual).

1. At least one of the three points is in no full affine cube.
2. If $`r\le7`$ and two points each lie in a full cube, then the third lies in no punctured cube.
3. For $`r=7`$, if the roles in part 2 occur and $`P`$ is 3-connected, $`g_5(P)\ge0`$, by taking the third point as the mark in the single-triangle loss classification. For every other single-triangle rank-seven matroid there is also a choice of mark for which only parallel-hub losses can remain.

## Linear algebra proof

Represent $`P`$ by nonzero vectors in $`V=\mathbf F_2^r`$ and let $`U=\langle T\rangle`$. All outside points project injectively to $`V/U`$: two distinct outside points in the same coset differ by a nonzero point of $`T`$, yielding another triangle. For a cube or punctured cube containing $`p_i`$, its rank-four span intersects $`U`$ in exactly $`\langle p_i\rangle`$. Every nonzero vector in the linear direction subspace of these affine cube vertices is a difference of at least three pairs of present vertices. If the intersection with $`U`$ had rank two, some nonzero $`U`$-point other than $`p_i`$ would be in that direction subspace, a contradiction.

After translating the vertices by $`p_i`$, the direction subspace maps bijectively to a dimension-three space $`W_i\subset V/U`$. Denote its inverse linear lift by $`\ell_i:W_i\to V`$. The actual vertices other than $`p_i`$ are the vectors $`p_i+\ell_i(a)`$ for $`a\in W_i-\{0\}`$, with exactly one possible exclusion $`a=m_i`$ for a punctured cube. Suppose that a cube or punctured cube has been chosen for each $`p_i`$. Consider

```math
\Phi:W_1\oplus W_2\oplus W_3\longrightarrow V,\qquad
(a_1,a_2,a_3)\longmapsto \ell_1(a_1)+\ell_2(a_2)+\ell_3(a_3).
```

Its kernel has dimension at least $`9-r`$. A nonzero kernel vector avoiding the omitted coordinates cannot have just one nonzero entry by injectivity. If it has just two, then the corresponding two actual vertices would project to the same point modulo $`U`$ and would differ by $`p_i+p_j`$, contradicting the unique triangle. Hence all three entries are nonzero. Their actual vertices are pairwise distinct since their quotient coordinates sum to zero and are all nonzero. But their sum in $`V`$ is $`\Phi(a_1,a_2,a_3)+p_1+p_2+p_3=0`$, a new triangle. This proves part 1 by $`9-r\ge1`$. If at most one vertex $`m_i`$ is omitted, the subspace kernel contains a nonzero vector avoiding it whenever its dimension is at least two: impose one more homogeneous equation, given by a linear functional on $`W_i`$ which is one at $`m_i`$. This proves part 2.

The parallel hub requires a punctured cube through the mark, while the other bad exterior requires a full cube. This gives part 3 using the two preceding conclusions.

### General dimension observation

The same argument works for affine shores of larger dimensions meeting a unique triangle at the three marks: let their affine dimensions be $`d_1,d_2,d_3`$, and assume their direction subspaces meet $`U`$ trivially after translation. If the sum of the $`d_i`$ exceeds the rank by more than the number of individually omitted vertices, a nonzero relation survives the same homogeneous exclusions and gives another triangle. This is a geometric obstruction, not itself a general-rank nonnegativity theorem.
