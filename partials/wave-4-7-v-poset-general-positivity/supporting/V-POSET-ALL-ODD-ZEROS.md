# The predicted odd-order zero cases all hold

For [Hopkins, Conjecture 5.10](https://arxiv.org/abs/2006.01568), let d≥5 be odd, with d dividing n+2. Then the promotion power associated with a primitive dth root has **no fixed points unless d divides m**. This proves all predicted zero cases at those orders, including the ones not covered by the weaker necessary condition d|3m. The positive counts, and the general order-three count, are not proved here.

## A planar rotation lemma for ordinary Kreweras words

Suppose an ordinary Kreweras word with ℓ copies of each letter is fixed by a power of ordinary promotion whose boundary-position rotation has odd order d≥5. Then d divides ℓ.

By [Hopkins–Rubey, Theorem 1.3 and Proposition 5.3](https://link.springer.com/article/10.1007/s00029-021-00714-6), its underlying trivalent bipartite web is invariant under that rotation. All 3ℓ boundary vertices are white. Every connected component of the web touches the boundary: in their Construction 1, every component comes from a union of arcs with boundary ends, and replacing each crossing by a joined pair of vertices preserves connectivity from each arc to the boundary. Adding the edge cycle of the disk rim gives a connected embedded graph H.

An orientation-preserving automorphism of H fixing a half-edge is the identity. Indeed it fixes all incident half-edges at its base vertex by cyclic order, fixes their opposite half-edges, and propagates through the connected graph. In particular the automorphism g extending the web rotation has order d: its boundary action has order d, and g^d fixes every edge of the added rim pointwise as combinatorial edges with their ordered endpoints.

For any nonidentity power h of g, no edge of H is fixed setwise: its odd order prevents swapping endpoints, and a fixed half-edge would force identity. Here all edges have distinct endpoints; the bipartite web has no loops, and the rim length is at least three. On the cellular chains of the disk obtained from H and its faces, the traces of h are therefore the number of fixed vertices in dimension zero, zero in dimension one, and the number of fixed faces in dimension two. The last trace is unsigned because the embedding automorphism is orientation-preserving. The alternating trace equals the alternating trace on homology, which is 1 for the disk. (This follows by splitting chains into boundaries, homology, and lifts of boundaries and canceling the boundary traces.) Thus h fixes at most one vertex.

If a vertex orbit has size less than d, its stabilizer contains a nonidentity power of g. Since the group is abelian, that power fixes every vertex in the orbit, so the orbit has size one. But g cannot fix an interior trivalent vertex: its faithful cyclic-order action on the three incident half-edges would force d to divide 3. It fixes no boundary vertex either. Hence all vertex orbits have size d.

Let B,W be the numbers of black and white internal vertices. Both are multiples of d. Counting edge incidences in the web before adding the rim gives 3B=3W+3ℓ because all boundary vertices are white and have degree one. Thus d divides ℓ, proving the lemma.

## Back to bounded P-partitions

Write n+2=kd and suppose a word in the multi-Kreweras model is fixed by Pro^(2k). Use the double-arc deletion and standardization as in V-POSET-ODD-PACKETS.md. The number t of double arcs is a multiple of d, and they can all be deleted equivariantly. The residual contains ℓ=m−t copies of each letter, and its block-size pattern repeats every k blocks.

If ℓ=0 the result follows. Otherwise the standardized ordinary word has length 3ℓ and is fixed by ordinary promotion to the power 2(3ℓ/d): advancing 2k blocks advances its standardization by the sum of residual sizes in those first 2k blocks. This induces a boundary rotation of order d, since d is odd. The planar rotation lemma shows that d divides ℓ. With d|t this yields d|m as claimed.

## Additional order-three structure

Exactly the same trace argument for an order-three web rotation gives one fixed vertex or one fixed face, never both. If the vertex is fixed it is internal. Counting black minus white internal vertices modulo 3 shows that the rotation fixes a face if ℓ≡0 mod 3, a black vertex if ℓ≡1, and a white vertex if ℓ≡2. This gives geometric cases for the remaining order-three counts, but not a count of the graphs or their labelings.
