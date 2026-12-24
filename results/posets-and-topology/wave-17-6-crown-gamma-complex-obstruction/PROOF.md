> **ID:** `Wave 17.6` · **Category:** Result on Externally Posed Problem
> **Field:** Posets, set systems and topology · **Source Year:** 2026
> **Target / Source:** [Evidence Press preorder polytope release, next projects #2](https://www.evidencepress.org/releases/preorder-polytope-flag-spheres/)
> **Verification Status:** 🟡 Partial Lean 4 coverage of this entry. The coherent flag-choice clause fails on the six-element crown; this does not establish a general non-realizability claim for abstract flag complexes. [Lean scope and replay](../../../formalization/SCOPES.md).
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed.

> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/wave-17-6.md)
---

# Crown gamma vectors cannot be face vectors of flag complexes

**Published question and limits.** The second question under
“most valuable next projects” in the [Evidence Press preorder
polytope preprint release](https://www.evidencepress.org/releases/preorder-polytope-flag-spheres/)
(2026) asks for coherent choices of the matchings counted by
the gamma coefficients to form a flag or balanced complex.
The flag part has a negative answer even if one ignores how the
faces arose; we exhibit all crowns as obstructions. Coherent
balanced choices exist for every height-two poset. The balanced
question for arbitrary preorders, and flag *sphere* realization
of the original h-polynomial (Athanasiadis–Chapoton Conjecture
5.1(d)), remain open in this draft.

We use the prior Zhong/Evidence Press formula: for a finite
preorder $`\tau`$, $`\gamma_j`$ counts pairs of disjoint j-element
source and target sets admitting a matching upwards in $`\tau`$.
A pair is counted once, not once per matching. Interpret the
gamma polynomial $`1+\gamma_1 q+\cdots`$ as a prospective face
enumerator $`1+f_0q+f_1q^2+\cdots`$.

## 1. Crown obstruction for every size

A crown on $`2k`$ elements, $`k\ge3`$, has k lower and k upper
elements, and its bipartite comparability graph is the ordinary
cycle $`C_{2k}`$. Any choice of endpoints of a matching of
size $`j<k`$ admits at most one matching: the symmetric
difference of two distinct perfect matchings on those endpoints
would contain an alternating even cycle, which would have to
be the entire $`C_{2k}`$. At size k exactly two matchings
exist, on the one full choice of endpoints. Thus the gamma
polynomial is $`M(C_{2k};q)-q^k`$, where $`M`$ is the
ordinary matching enumerator. In particular

```math
\gamma_1=2k,\qquad
\gamma_2=\binom{2k}{2}-2k,\qquad
\gamma_k=1,\qquad \gamma_{>k}=0.
```

The excluded pairs of edges for $`\gamma_2`$ are the 2k
neighboring pairs on the cycle; since k≥3, they are below the
full-size exception.

If a flag complex had this face vector, the complement J
of its one-skeleton would have $`2k`$ vertices and $`2k`$
edges. Since faces of a flag complex are precisely cliques
of its one-skeleton, J would have a **unique** independent
set A of size k, and independence number k. Every vertex
outside A must have at least two neighbors in A: with zero
neighbors it enlarges A; with one, replacing that neighbor
gives another size-k independent set. The $`k`$ vertices
outside A therefore already use at least $`2k`$ edges between
A and its complement. Since this is the whole edge budget,
the complement of A is independent as well, a contradiction.

For $`k=3`$ this gives $`\gamma=(1,6,9,1)`$. By [Aisbett–Volodin
(2020)](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v27i2p43),
gamma vectors of spheres obtained from the boundary of the
cross-polytope by successive stellar edge subdivisions are
face vectors of flag complexes. Therefore no crown polynomial
can be realized by this entire construction class (dually,
2-truncated cubes, see [Volodin](https://arxiv.org/abs/1210.0398)).
This does not rule out other flag polytopal spheres.

## 2. A coherent simplicial realization for every preorder

Take a ground set consisting of all permitted directed
comparabilities $`x\to y`$ with $`x\ne y`$; for equivalent
elements both directions are available. Fix any total order
on this ground set. For each matchable pair $`(A,B)`$ of
disjoint endpoint sets choose the matching with the smallest
edge set in the induced lexicographic order (write its edges
in increasing order before comparing).
Every subset of a chosen matching is itself the chosen
matching for the corresponding smaller endpoint sets:
a better matching on those endpoints could be substituted
in the original without disturbing the remaining edges,
and its first symmetric-difference edge would make the
original matching lexicographically better, a contradiction.
The chosen matchings are thus the faces of a simplicial
complex. In size j they are in bijection with the matchable
endpoint pairs, since a directed matching determines its
two endpoint sets. Hence their face enumerator is the
gamma polynomial.

## 3. Balance on all height-two posets

For an antisymmetric poset with no chain of three elements,
the strict comparability graph, ignoring isolated vertices,
is bipartite between minimal and maximal elements. Its maximum
matching size $`\nu`$ is the degree of the gamma polynomial:
every matching canonically supplies an admissible endpoint pair
of its size, and conversely. By Kőnig's theorem take a vertex
cover of size $`\nu`$ in the comparability graph. For every
edge choose one of its endpoints in this cover as its color.
Any face in the canonical complex is a matching, hence its
colors are distinct. This is a proper coloring of the
one-skeleton with $`\nu`$ colors, the number of vertices in a
largest face, so the complex is balanced. In particular every
crown gamma vector is balanced but not flag. For a crown one
can equivalently take the ordinary matching complex of the
cycle and delete just one of its two top facets, keeping all
proper subfaces and using the cover colors.

## Priority limit

The matchable-endpoint gamma interpretation is prior; the
cross-polytope subdivision exclusion uses the cited prior
realization theorem. Searches by title, crown gamma values,
canonical matchings and their balanced/flag realizations,
including relevant public agent-assisted proof indexes,
did not locate these answers. No assertion about all-preorder
balanced realizability or original flag-polytopal realization
follows from the obstruction.

## Statement, Lean coverage and prior work (verification campaign)

**Statement.** Source: the release page of *Preorder polytopes: matching endpoint pairs, flag spheres and the Athanasiadis–Chapoton conjectures* (Evidence Press, 15 Nov 2026; Zenodo [24235777](https://zenodo.org/records/24235777)), "most valuable next projects", item 2: "Can the matchings be chosen coherently so that the complex whose faces count the gamma-coefficients is flag, or balanced?" Here $`\gamma_j(\tau)`$ is the number of pairs $`(A,B)`$ of disjoint $`j`$-sets with a bijection $`\phi:A\to B`$, $`a\le_\tau\phi(a)`$ (release, Theorem 3.4). This note proves: (1) for every crown on $`2k\ge6`$ elements no flag simplicial complex at all has face vector $`\gamma`$, so in particular no coherent choice is flag; (2) for every finite preorder the lexicographically least matchings form a simplicial complex with face vector $`\gamma`$; (3) for every poset of height at most two this complex is balanced. Balanced realizations for preorders of larger height, and flag-sphere realization of $`H_\tau`$ for preorders with a crown, are not addressed.

**Lean coverage (🟡).** [`formalization/KiwiLean/Wave17_6.lean`](../../../formalization/KiwiLean/Wave17_6.lean) proves, for the six-element crown only, `crown_counts` ($`\gamma=(1,6,9,1)`$) and `no_flag_representatives`: no set of matchings containing exactly one matching for each matchable endpoint pair is flag (every clique of its one-skeleton a face). Not covered by Lean: the statement for all $`k\ge3`$, the stronger statement (1) about arbitrary flag complexes, and parts (2) and (3).

**Prior work and what is new.** The matchable-pair formula for $`\gamma`$ is from the Evidence Press release (Theorem 3.4) and, in another form, Y. Zhong, [arXiv:2611.16858](https://arxiv.org/abs/2611.16858) (12 Nov 2026); preorder polytopes and the flag-sphere conjecture 5.1(d) are from C. A. Athanasiadis and F. Chapoton, [arXiv:2605.26916](https://arxiv.org/abs/2605.26916). The release's own crown result (Proposition 5.7: no flag regular unimodular triangulation of its two polytopes) is a different statement. The realization theorem used in §1 is N. Aisbett and V. Volodin, *Geometric realization of γ-vectors of subdivided cross polytopes*, Electron. J. Combin. 27(2) (2020) P2.43, [doi:10.37236/9301](https://doi.org/10.37236/9301), which the authors describe as partially solving a conjecture of Nevo and Petersen (that γ-vectors of flag spheres are f-vectors of balanced complexes; f-vectors of flag complexes are f-vectors of balanced complexes by Frohmader's theorem). Kőnig's theorem is used in §3. No earlier answer to the release's question was found; parts (1)–(3) are short arguments.

**Reproducibility.** [`checks/replay_crown_gamma_complex.py`](checks/replay_crown_gamma_complex.py) is SANITY-ONLY (the proofs do not use it). It checks the crown γ-polynomials for $`3\le k\le9`$, hereditary closure and the cover coloring of the lexicographic complex on 300 seeded random bipartite graphs, and that no graph on six vertices with nine edges has exactly one triangle (the $`k=3`$ case of (1)). Command: `python3 checks/replay_crown_gamma_complex.py` (standard library only); expected output `7 crown gamma vectors; 300 canonical balanced complexes; 5005 six-vertex nine-edge graphs`; under 1 s.
