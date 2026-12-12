> **ID:** `Wave 17.3` · **Category:** Result on Externally Posed Problem
> **Field:** Graphs, algorithms and games · **Source Year:** 2026
> **Target / Source:** [Fokam Souop–Bitjoka, arXiv:2608.30894, Conj. 13 / Problem 1](https://arxiv.org/abs/2608.30894)
> **Verification Status:** 🟡 Partial Lean 4 coverage of this entry. Five-vertex insertion-only uniqueness refuted by a star and broom tie; the two-sided edit result is not formalized. [Lean scope and replay](../../../formalization/SCOPES.md).
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed.
> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/wave-17-3.md)

---

# The exact extremizers for Cayley completion and Cayley edit distance

**Published source.** Fokam Souop and Bitjoka,
[The Cayley Completion of a Graph](https://arxiv.org/html/2608.30894v1#S7.SS1)
(2026), Conjecture 13 and Problem 1. We use exactly their model:
connected simple G, connected abelian Cayley hosts on the same
n vertices, and either insertions only ($`\gamma^+`$) or arbitrary
edge insertions and deletions ($`\gamma_\triangle`$), normalized
by the number m of original edges.

**Theorem.** For every $`n\ge4`$:
- The star is the unique maximizer of $`\gamma^+`$ if n is even.
  For odd n it ties with exactly one other graph: the broom
  $`B_n`$ obtained by subdividing one edge of $`K_{1,n-2}`$.
  Both have $`\gamma^+=(n-2)/2`$. Thus the first half of
  Conjecture 13 is false for every odd $`n\ge5`$.
- The star is the unique maximizer of $`\gamma_\triangle`$, with
  the source's value $`2-3/(n-1)`$. For $`n\ge7`$, $`B_n`$ is the
  unique runner-up, with $`\gamma_\triangle=2-5/(n-1)`$.

## Insertions only

The source proved that equality against the star forces $`m=n-1`$
and forces every possible abelian Cayley supergraph on the same
vertices to be complete: otherwise some proper host costs strictly
fewer insertions, and if $`m>n-1`$ even the complete host is already
cheaper proportionally. Hence only trees need be considered.

For even n the complement of any nonstar tree has a perfect
matching. Here is a direct proof. Take a maximum matching of the
complement. The unmatched vertices form a clique in the tree,
hence if the matching is not perfect there are exactly two,
say x,y, with xy a tree edge. For any matched edge ab, neither
xa,yb nor xb,ya can both be edges of the complement, since either
pair would augment the matching. Moreover no vertex can be a
tree-neighbor of both x and y, since that would give a triangle
in the tree. The only possible way to obstruct both augmentations
is that a,b are both tree-neighbors of x, or both tree-neighbors
of y. Therefore the whole tree consists of the edge xy and leaves
on its two endpoints. If both endpoints have at least one leaf,
match x to a leaf at y and y to a leaf at x in the complement;
all remaining leaves form an even clique and can be paired.
If one endpoint has no leaves, the original tree was a star.
This proves the claim. As the source observes, the complement
of a perfect matching is an abelian Cayley graph (cyclic group
with the involution omitted), so all nonstars have a proper host.

For odd n, a regular graph has even degree by the handshake lemma.
The broom has maximum degree n−2, hence a regular supergraph on
those n vertices must have degree n−1. It therefore ties the star.
It is the only nonstar tree with maximum degree n−2: there is one
vertex missed by the high-degree vertex, and the sole tree edge
not incident to the high-degree vertex must join that missed
vertex to one neighbor of the high-degree vertex.

If a tree on odd n has $`\Delta\le n-3`$, its complement H
has minimum degree at least two. Also, for each
$`2\le j\le(n-1)/2`$ and $`n\ge7`$, there cannot be j vertices
of H of degree at most j. They would give j tree vertices each
of degree at least n−1−j, hence would use at least
$`j(n-2-j)>n-2`$ of the tree's total degree excess
$`\sum_v(\deg_T(v)-1)=n-2`$.
The strict inequality follows by evaluating the concave quadratic
at the endpoints $`j=2,(n-1)/2`$: the values are $`2(n-4)`$
and $`r(r-1)`$ with $`r=(n-1)/2\ge3`$, both greater than n−2.
Thus the [Pósa degree criterion](https://real.mtak.hu/201261/)
applies to H. For n=5 the only tree with $`\Delta\le2`$ is
P5, whose complement contains the cycle $`1,3,5,2,4,1`$
using its natural path labels. As in the source, the complement
of a Hamiltonian cycle is a connected cyclic Cayley host in this
range (it contains the steps 2 and 3 up to sign, or is a 5-cycle
at n=5). Therefore these trees do not tie the star. In particular
the odd-order tie contradicts the source's census *uniqueness*
sentence already at n=5; no claim about the cause of the
discrepancy in the deposited data is needed.

## Insertions and deletions

Every connected nonstar graph on $`n\ge4`$ contains a path on
four vertices, not necessarily induced. Indeed a nonstar spanning
tree has such a path; if a spanning tree is a star, any extra edge
between leaves can be combined with the center and a third leaf.
Order the vertices cyclically so the three edges of this path
are consecutive pairs. The cyclic Cayley host then shares at
least three edges with G, giving at most $`m+n-6`$ edits.
If $`n\ge6`$, division by $`m\ge n-1`$ bounds the normalized
cost by $`2-5/(n-1)`$, strictly below the star's value from the
source. For n=4,5 the bound $`1+(n-6)/m<1`$ already suffices.

When $`n\ge7`$, the bound is strict for any non-tree because
$`n-6>0`$ and $`m>n-1`$. On a tree, four edges forming a linear
forest likewise improve the bound strictly: place each forest path
as a consecutive block in the cyclic order. For a tree of diameter
at least four use a path of four edges. A tree of diameter three
is a double star; if each center has at least two leaves, use two
disjoint two-edge paths, one through each center. A nonstar tree
left over must therefore be the broom.

Every connected Cayley host is d-regular for some $`d\ge2`$.
The broom has all but one edge incident to its main center,
so it can share at most $`d+1`$ edges with the host. Its edit
cost is at least

```math
(n-1)+nd/2-2(d+1)
= (n-1)-2+(n/2-2)d
\ge 2n-7 ,
```

where the last inequality uses n≥4 and d≥2. The cycle construction
sharing three edges attains $`2n-7`$. Dividing by n−1 gives the
runner-up value claimed above.

## Prior work and what is new

Source: R. Fokam Souop and L. Bitjoka, *The Cayley Completion of a Graph*,
[arXiv:2608.30894](https://arxiv.org/abs/2608.30894) (v1, 31 Aug 2026). Credited to the
source: the definitions of $`\gamma^+`$ and $`\gamma_\triangle`$ (with connected hosts,
Convention 23), $`\gamma^+\le n/2-1`$ with the star attaining it and the reduction of
uniqueness to trees with no proper host (Theorem 12 and the paragraph after it), the hosts
$`K_n`$ minus a perfect matching and $`K_n`$ minus a Hamiltonian cycle, and
$`\gamma_\triangle(K_{1,q})=(2q-3)/q`$ (Theorem 8). Conjecture 13 asserts that the star is the
unique maximizer of both invariants for $`n\ge4`$; Problem 1 asks for a proof. The source's
census statement that the star is the unique maximizer for $`n\le7`$ is contradicted at
$`n=5,7`$ by the broom.

The even-order step (the complement of a non-star tree on $`n\ge4`$ vertices has a perfect
matching) is also a special case of the packing theorem of B. Bollobás and S. E. Eldridge,
*Packings of graphs and applications to computational complexity*, J. Combin. Theory Ser. B
25 (1978) 105–124: graphs with maximum degrees at most $`n-2`$ and at most $`2n-3`$ edges in
total pack unless they form one of seven exceptional pairs, none of which contains a tree;
here the edge total is $`(n-1)+n/2\le 2n-3`$. The odd-order step uses Pósa's criterion
(L. Pósa, *A theorem concerning Hamilton lines*, Magyar Tud. Akad. Mat. Kutató Int. Közl. 7
(1962) 225–226).

What this writeup adds: the parity obstruction showing that the broom ties the star for
every odd $`n\ge5`$ (so the $`\gamma^+`$ half of Conjecture 13 is false for odd $`n`$ and true
for even $`n`$), the exact list of $`\gamma^+`$ maximizers, the proof of the
$`\gamma_\triangle`$ half for all $`n\ge4`$, and the runner-up value for $`n\ge7`$. The same
authors' later papers on induced embeddings ([arXiv:2611.38607](https://arxiv.org/abs/2611.38607),
[arXiv:2611.38617](https://arxiv.org/abs/2611.38617), 28 Nov 2026) concern a different
invariant and do not revisit Conjecture 13. Searches of arXiv, Zenodo and the web found no
other treatment of the conjecture.

## Reproducibility

Computation role: SANITY-ONLY (all claims are proved in the text; Lean independently
certifies the $`n=5`$ tie).

```
python3 checks/replay_cayley_extremizers.py
```

Standard library only; runtime about 0.5–2 s. Expected output:
`22 exact tree/Cayley host censuses; 1260 complement matching, Hamiltonicity, or Pósa profile replays`.
For every tree on 4–7 vertices it computes $`\gamma^+`$ and $`\gamma_\triangle`$ exactly over all
abelian groups of that order (cyclic, and the Klein group at 4) with connected hosts, and
asserts that the $`\gamma^+`$ maximizers are the star (even $`n`$) or the star and the broom
(odd $`n`$), that only the star attains the edit value $`2n-5`$, and that the broom has edit
cost $`2n-7`$ at $`n=7`$. For 30 random trees of each order $`8\le n<50`$ it checks the
complement-matching criterion (even $`n`$), Hamiltonicity of the complement (odd
$`n\le21`$) or the Pósa degree profile (odd $`n>21`$). Non-tree graphs are covered only by the
written argument.
