# Wave 45.5 verification

`KiwiLean.Wave45_5.exact_planar_specialty` states that the table entry is the greatest element of the set of possible scores of finite simple planar graphs with exactly the specified number of edges. Its scope is 10–29, 31 and 32 edges. A drawing assigns distinct points in the real plane to vertices and simple continuous arcs to edges, with intersections permitted only at shared endpoints. The specialty is the sum over unordered edges of the smaller endpoint degree. [Sah–Sawhney, Question 24](https://arxiv.org/pdf/1801.02532#page=18)

## Replay

From the repository root, with Bash, Python 3.10 or later and a C++17 compiler:

```bash
bash results/graphs-and-algorithms/wave-45-5-planar-specialty-question-24/checks/replay-planar-specialty.sh
```

From `formalization/`, with the pinned Lean toolchain and mathlib dependencies:

```bash
lake build KiwiLean.Wave45_5
for file in KiwiLean/Wave45_5*.lean; do
  lake env lean -j1 -DwarningAsError=true "$file" || exit 1
done
```

## What Lean checks

- It checks all 22 lower witnesses unconditionally. Each has explicit vertices, edges and integer coordinates. Determinant tests imply that an edge contains no other vertex and that distinct edges meet only at a shared endpoint. Lean computes the actual edge count and specialty and promotes the straight-line segments to simple continuous arcs.
- It identifies one vertex from each connected component, preserving the edge count and increasing specialty weakly. It proves the signed degree-layer bound for the resulting connected graph. At greater-than-minimum order, the finite degree scan leaves three profiles. Lean deletes their specific low vertices and either reconstructs the graph from its saturated core or bounds its score directly. At 26 edges the minimum-order maximum is 120, and the explicit larger-order witness attains 122.
- At minimum order it proves that completing the graph to a triangulation leaves at most two edges to delete. Its catalogue transfer theorem transports the finite calculation back to the original graph along an actual graph isomorphism.
- The separate endpoint theorems prove the attained maxima 151 and 155 without either finite scan or the triangulation catalogue. The 32-edge proof uses the absence of a planar graph with twelve vertices of degree five and one of degree four. This is Schmeichel–Hakimi, Theorem 2, also used explicitly by Sah and Sawhney. [Schmeichel–Hakimi](https://doi.org/10.1137/0132048), [Sah–Sawhney, end of Theorem 23](https://arxiv.org/pdf/1801.02532#page=18)

## External premises of the full theorem

1. `PlanarInputs` lists Fáry straightening, Euler's simple-planar edge inequality, planar one-point union, same-vertex triangulation augmentation, small triangulation catalogue completeness, and the single Schmeichel–Hakimi degree obstruction. For the union, choose a face incident to the designated vertex of each component as its outer face, embed the components in disks meeting only at those vertices, and straighten the resulting drawing. Lean handles the abstract vertex identifications, connectivity, edge counts and score comparison. [Straightening, Euler's formula and the triangulation lemma](https://jeffe.cs.illinois.edu/teaching/comptop/2020/notes/11-straight-line-planar.html)
2. Catalogue completeness says that every saturated planar graph on 5–12 vertices is isomorphic to a decoded row of the bundled graph6 file. The generator starts from the tetrahedron and applies every topological vertex split. Exchanging old and new vertices identifies the two complementary choices of arc between the same neighbors. The rotation-system key retains one representative per isomorphism class. The mathematical generation theorem and the C++ implementation are outside Lean. An independent Python comparison constructs a bijection between the generated rows and all 9,149 literal rows, verifying every vertex relabeling against the full edge sets. Lean reads that same graph6 file. [Sphere triangulations by vertex splitting, Proposition 6.1](https://link.springer.com/article/10.1007/s10898-021-01008-z), [Brinkmann–McKay on planar graph generation](https://users.cecs.anu.edu.au/~bdm/papers/plantri-full.pdf)
3. `CatalogueReplay` supplies numerical upper bounds for the decoded triangulations after at most two edge deletions, for two leaf attachments to the order-9 and order-10 cores, and for a pendant path on an order-11 core. The C++ replay re-evaluates all surviving edges with their changed endpoint degrees. It checks 4,097,591 triangulation subgraphs and 28,804 pendant extensions on each catalogue. A second C++ scorer constructs adjacency masks from the literal rows, recomputes degrees and checks the same deletion and attachment families.
4. `FiniteProfileCheck` concerns signed integer bounds on lists of degrees. The original replay checks 1,159,810 admissible partitions including minimum order. An independently implemented fixed-length enumeration checks all 1,120,172 larger-order profiles, finding the three exceptional bounds 104, 122 and 138. Lean proves that the degree list of every graph to which this step applies satisfies the finite check's hypotheses.

McKay previously reported the fixed-order triangulation maxima through 12 vertices. Sah and Sawhney supplied the 32-edge witness. Their credit applies to these parts of the table; the result here answers their fixed-edge question including graphs of larger order. [McKay's computation](https://mathoverflow.net/a/273694), [Sah–Sawhney's construction](https://arxiv.org/pdf/1801.02532#page=18)
