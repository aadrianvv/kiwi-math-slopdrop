# Antipodal rational cover: all first-order reduct CSPs

**Theorem.** Every finite-signature relational reduct (same domain, parameter-free first-order definitions) of Cherlin's \(\widehat{\mathbb Q}\) has polynomial-time CSP or pp-constructs \(K_3\) and has NP-complete CSP.

Use the description in [Pawliuk–Sokić, §3.4](https://arxiv.org/pdf/1712.09461#page=20), reversing the row order if needed: the rows \(q\) form a dense linear order without endpoints, with two vertices \((q,i), i\in\mathbb F_2\), in each row. Mates are nonadjacent. Between different rows the bin
\[
 R_{xy}=i_x-i_y+1_{q_y<q_x}
\]
is zero just for a forward arrow \(x\to y\). Equivalently, on a circle of circumference 2 use both lifts of every fractional coordinate from a countable dense row set, taking arrows at positive distance less than 1. This is the antipodal version of \(S(2)\): the transversal diagrams, one point at most per row, are exactly those of \(S(2)\). The cyclic row order on three different rows is detected by the cyclic sum of their bins, independently of the sheets. Every finite isomorphism extends: align the rows by a circular-order automorphism, lifting by a sheet change of 1 on rows crossing the cut, then use a global sheet change if required. Thus the fixed-template CSP is in NP by guessing finite row and sheet data.

We use the forward changes, finite reductions, pp-power transfer and pp orbit test of the [circular companion](csp-circle-all.md), §1. All actions on finite diagrams below refer to endomorphisms of a fixed reduct \(A\).

## 1. Splitting a row, or preserving complete rows

If some endomorphism identifies two adjacent vertices, iterate such identifications by homogeneity until a tuple occupies at most one row, reducing to a finite template. Otherwise every point has at most two preimages. If some endomorphism identifies the two mates, or sends mates to distinct rows, every finite tuple can be moved to a transversal. Indeed move one repeated row (both mates present) to the witness. Complete the other rows in the prescribed order, with their prescribed sheets, while requiring that different rows have disjoint sets of image rows. At each step this rules out only finitely many input rows, by the preimage bound. Thus the number of repeated rows strictly decreases; equal entries of the tuple are counted just once for this argument. Iterate.

There is a transversal copy of \(S(2)\), choosing one sheet in each row with each choice dense. Its induced reduct is first-order definable there by the transversal diagram description. Hence the transversal case follows by homomorphic equivalence and the \(S(2)\) theorem.

We may now assume mates always go to mates. Distinct rows go to distinct rows: the first row uses both output points, so a second row with the same image row would create a collision on an adjacent pair. Every endomorphism on a fixed finite set of **complete** rows therefore maps that set bijectively to another such set. The two sets are isomorphic for the base, by matching rows increasingly and sheets identically. Returning the image by this isomorphism makes the action on the finite set a permutation, invertible there by positive powers. On forgetting points, every finite forward change is thus reversible by a forward change on its image. Every such change extends to an automorphism of \(A\): use forward extension by its witnessing endomorphism and backward extension by reversing, extending and reversing back. The union by back-and-forth preserves all relations in both directions. Each individual orbit of \(G=\operatorname{Aut}(A)\) is consequently pp-definable by the orbit test.

## 2. Kernel and row quotient

Let \(J\) be the quotient of \(G\) on rows. It is closed, by taking a subsequence of lifts convergent on each sheet bit along a converging sequence of row permutations. It contains all circular-order automorphisms, as noted above. By [Cameron's list, e.g. §2 here](https://www.lix.polytechnique.fr/~andras.pongracz/rog.pdf) it is the circular-order group, its extension by reversal (the separation group), or the full symmetric group.

The kernel \(N\) lies in \(\mathbb F_2^{\mathbb Q}\), contains the constants and is invariant under pure increasing row reindexings. It is either all or just the constants. Indeed if proper, closedness gives a nonzero annihilating linear form of finite support. Move only one point of that support by an increasing reindexing and add the two forms. Thus one two-point equality, hence every such equality, holds in the kernel.

If \(N\) is diagonal (constants), the quotient cannot be symmetric. For suppose it were. For each transposition \(\tau\) take the input sheet-change bits \(\lambda_\tau\) of a lift, well-defined modulo constants. Lifts of disjoint transpositions \(\tau,\sigma\) commute modulo the kernel, giving
\[
         (1+\sigma)\lambda_\tau=(1+\tau)\lambda_\sigma
              \quad\text{modulo constants}
\]
where the permutations act by precomposition. The sides have disjoint finite supports, hence both vanish. Thus \(\lambda_\tau\) is constant off the support of \(\tau\); its values at the two endpoints agree by squaring the lift. Normalize it to \(\epsilon 1_{\operatorname{supp}\tau}\); the bit \(\epsilon\) is independent of the transposition by conjugation by pure increasing reindexings. Lifting \((ab)(bc)(ab)=(ac)\) now gives \(\epsilon=0\): in the left product each moved letter encounters exactly two swaps, so its sheet change is zero, while the right product changes the endpoints by \(\epsilon\), with no discrepancy allowed off the three rows. Thus all pure transpositions lift and by closedness so do all pure permutations. But the base group contains a nontrivial cut rotation with a nonconstant sheet change, impossible.

With diagonal kernel and circular-order quotient, \(G\) is exactly the base group because the latter already projects onto the quotient with that kernel. In the separation case take a decreasing row permutation and a lift. Its input bit differences are invariant under increasing reindexings: compare precomposition with any pure increasing reindexing to postcomposition with its pure conjugate, also increasing. Hence the differences are constant on unordered pairs, necessarily zero by a triple. Thus the pure decreasing lift belongs to \(G\) and \(G\) is exactly the base group extended by arrow reversal.

## 3. The CSP alternatives

**Diagonal kernel.** In the base group case the forward arrow is one pp orbit. Use precisely the short-arc comparison gadget of §4 of the [circular companion](csp-circle-all.md) for \(k=2\). The lifted endpoints are all within an arc of length less than 1 and the two-step paths have length strictly less than 2, so the possible antipodes introduce no new sign pattern. The open choices for witnesses are unchanged. In the reversal case the orbit of the transitive four-tournament, up to simultaneous reversal, is one pp test. The fixed-length positive-arrow walks of the same §4 work by density without using any antipodal pair in a step, and one-sided neighborhoods remain transitive. The NAE code there therefore pp-constructs \(K_3\) in both cases.

**Full kernel, nonsymmetric quotient.** Every row action in \(J\) can be lifted with arbitrary individual sheet choices. Thus in the circular case the pullback of strict cyclic order \(C(x,y,z)\) on three distinct rows is a single pp orbit; in the separation case the pullback of the strict separation relation on four distinct rows (the two pairs alternate) is a single pp orbit. Here are direct pp gadgets on rows, with all frame parameters included in the pp-power code and identified across an edge.

For separation, cutting at a fixed frame point gives strict betweenness \(B(x,y,z)\) on the other rows by requiring the frame--\(y\) pair to alternate with \(x,z\). Equality of two strict comparison signs of \((x,y),(u,v)\) is
\[
 \exists p,q\quad B(p,x,y)\land B(x,y,q)\land B(p,u,v)\land B(u,v,q).
\]
For cyclic order use three cyclic frame points and take two disjoint open arcs between consecutive ones as low and high bands. For a low pair \(x,y\) and a high pair \(u,v\) the formula
\[
                         \exists t\quad C(x,t,y)\land C(u,t,v)
\]
on distinct endpoints holds exactly when the two pairs are not both increasing in their bands: increasing intervals are disjoint, and the complement of an increasing interval contains the other band; for two decreasing pairs one can use the unused gap. Equality is automatically excluded within each pair. Require this test on \((x,y),(v,u)\) and on \((y,x),(u,v)\) to impose equal signs; a common high pair compares any two low pairs. In either construction validity follows by self-comparison and NAE by copying signs to three cyclic comparisons in a linear interval. The exactly-one code of the companion gives \(K_3\). Arbitrary choice of representatives works for these pullbacks.

**Full kernel, symmetric quotient.** This is a first-order reduct of the pure infinite matching, not a new matching classification. Use [Bodirsky–Martin–Pinsker–Pongrácz, arXiv:1602.05819v3, Theorem 8.3](https://arxiv.org/pdf/1602.05819#page=39): case (1) is homomorphic equivalence to an equality reduct, cases (2),(3) are in P, and case (4) gives a uniformly continuous projective height-one clone homomorphism. The latter implies pp-constructibility of \(K_3\) by [Barto–Opršal–Pinsker, Theorem 1.8](https://www.dmg.tuwien.ac.at/pinsker/papers/doubleshrink/pinsker_doubleshrink.pdf#page=4), including the projections into the polymorphisms of \(K_3\). For case (1) the unary-base pp dichotomy of the companion applies. This exhausts the possibilities.
