# A reconnection identity and a nonvanishing probability bound

**Partial result for Wave 6 #5.** Let σ be any fixed directed Hamiltonian cycle, let τ be an independent uniform directed Hamiltonian cycle on the same n≥2 vertices, and let Z count even minus odd Eulerian arc subsets in their directed union, keeping arcs distinct. Then

```math
\begin{aligned} n=3k &: \Pr(Z \equiv 2 \bmod 4 \mid \sigma) \ge 2^{1-k},\\ n=3k+r &: \Pr(Z \equiv 2 \bmod 4 \mid \sigma) \ge \frac{n}{(n)_r}\, 2^{-k}\qquad (r\in\{2,4\}), \end{aligned}
```

where (n)_r is a falling factorial, using r=4 for residue 1. In particular a uniform lower bound on all n is Ω(n^(−3)·2^(−n/3)). The underlying statement is exact: in each of the reconnection cubes described below, an odd number of Hamiltonian reconnections have Z≡2 mod 4. The bound decays and does not settle whether P(Z=0)→0.

## One cycle fusion

For a directed cycle D define its graph polynomial as P_D=∏_(u→v in D)(x_u−x_v). For any balanced directed union of two spanning directed 2-factors, the coefficient of ∏x_v² in the product equals the signed Eulerian count, by expansion around the all-tails choice.

Take vertex-disjoint directed cycles C and B, retaining arcs with multiplicity. Cut p→q in C and b→a in B. Let the forward path through B from a to b have r vertices, and consider the Hamiltonian cycles of C∪B's vertex set obtained by splicing either this path or its reversal between p and q. Write their graph polynomials P₀ and P₁. The path reversal changes its internal polynomial sign by (−1)^(r−1). The simple identity

```math
(x_p-x_a)(x_b-x_q) - (x_p-x_b)(x_a-x_q) \\
= (x_b-x_a)(x_p-x_q)
```

therefore gives **P_C P_B = P₀ − (−1)^(r−1) P₁**. This is a polynomial identity, and so survives multiplication by any other factors and extraction of the central coefficient. In particular for triangle B the sign is subtraction; in each fusion the other cycle's orientation is preserved.

## Iterating for triangles and sampling

Partition the n labels into ordered directed triangles T₀,…,T_(k−1), select a cut in each, and distinguish a vertex p of T₀ where the cut starts. At each step insert the next triangle immediately after p, assigning the two terms in the fusion identity to its two possible path orientations. In every current Hamiltonian cycle through the previously inserted vertices, p has one well-defined successor; this is the edge cut for the next insertion. By induction the product ∏ P_(T_i) is the alternating sum of 2^(k−1) Hamiltonian cycle polynomials. Their cycle order from p consists of the triangle paths in reverse insertion order, with the remaining vertices of T₀ fixed at the end. Consequently the 2^(k−1) choices are distinct (each independently changes the endpoint order of its triple).

Multiply by P_σ and extract ∏x_v². The left coefficient is 2 modulo four by the classical [Fleischner–Stiebitz cycle-plus-triangles parity theorem, in Petrov's multigraph formulation](https://arxiv.org/abs/1512.06205). Every right coefficient is even: complementing the selected arcs is a fixed-point-free involution on Eulerian arc sets and preserves their parity since the total arc count is 2n. It follows that dividing by two and reducing modulo two gives an odd number of right coefficients that are 2 mod four. In particular at least one is.

Sample all ordered triangles, cuts, and the distinguished cycle as the blocks of a uniformly random linear ordering of all n labels (with a consistent choice of cut from the listing). Choose the k−1 reversal bits independently and uniformly. Conditional on the listing, the good fraction of reconnections is at least 2^(1−k). Unconditionally each fixed reversal-bit vector produces a uniform directed Hamiltonian cycle: the output is a fixed reordering of the uniform label list, considered up to cyclic rotation. Sampling the bits independently of σ proves the conditional bound.

## Two or four extra vertices

Let B be the directed r-cycle on r consecutive vertices of σ in that same order, with r=2 or 4 (for r=2 the two arcs are distinct). On the remaining 3k vertices let F be any partition into directed triangles. The union σ+(B∪F) still has central coefficient 2 modulo four. Here is a parity proof extending the step above.

Use Laurent factors ∏(1−x_v/x_u) for each consistently oriented cycle: the central coefficient is the constant term of their product. A nontrivial exponent pattern on a single cycle consists of as many +1 as −1 vertices, alternating along that cycle. Each such coefficient is ±1, by the unique switch of the factor-selection bit at each ±1 vertex. The all-zero pattern instead has coefficient 1+(−1)^(cycle size). In the central coefficient of σ+(B∪F), pair each nonzero exponent vector on σ with its negative. Complement all factor choices in both 2-factors; there are 2n factors total, so the pair gives twice the same signed term. If any component of the split 2-factor is inactive, its zero-pattern coefficient is even and the pair contributes zero modulo four. The globally zero pattern likewise contributes a multiple of four. Thus half the central coefficient, modulo two, counts the following choices without signs: select a nonempty even subset on each split component, then give the selected vertices alternating signs along σ, with the inherited signs also alternating on each split component. The two global sign choices are a single pair in this count.

On B, the selected vertices follow the same cyclic order in B and σ. They are consecutive as a block among all selected vertices of σ, and their number is even. Their signs therefore alternate in B automatically, and removing them leaves the same alternation condition on the triangles read along σ with B deleted. The triangle-only count is odd by the classical parity theorem and the same pairing argument (if none remain the empty choice has count one). There are 2^(r−1)−1 nonempty even subsets of B, an odd number. The combined count is thus odd and the split coefficient is 2 modulo four.

In the uniform linear listing used for sampling, designate the first r vertices as the base cycle B and the rest in triples. The event that the ordered base is a consecutive forward r-block in σ has probability n/(n)_r. On this event the same expansion by inserting triangles after the first base vertex gives at least one good outcome among its 2^k choices. As before each fixed reversal vector gives a uniform marginal τ without conditioning on that event. This proves the claimed bound for both remaining residues.

## What this does and does not give

This is a nonvanishing probability bound for the actual independent two-cycle model, on both parities and in all residue classes. More importantly, it imposes a deterministic parity constraint on each cube of local changes to one cycle. The constraint alone does not force a large good fraction: an odd number per cube can be just one, and other overlaps or stronger distributional information would be needed. No claim is made for different sampling models or for positive limiting probability.

**Prior art.** The two-term algebra is an elementary Plücker relation and the nonzero split coefficient is precisely the classical cycle-plus-triangles theorem, not new. The candidate incremental result is using triangle fusion and uniform label symmetry to obtain this particular reconnection constraint and quantitative lower bound in [Dvořák's independent two-cycle question](https://arxiv.org/abs/2511.02892). No matching application was located in the initial check; no priority claim. Check with `python3 check_hamiltonian_eulerian_triangle_fusion.py`.
