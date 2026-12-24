# Fixed-height king strips: exact finite-state optimization and eventual quasi-affinity

**Scope.** [Farhan–Klavžar–Kuziak–Yero (2026), Problem 1](https://arxiv.org/abs/2607.10311) asks for the multiset dimension of every rectangular king grid. [Allikvere (2026), arXiv:2607.28813](https://arxiv.org/abs/2607.28813), settles squares and height three, obtains linear bounds for other fixed heights, and leaves a complete rectangular formula open in §§12,19. We give an exact algorithm for any fixed height, linear in the width in min-plus arithmetic operations, and prove that the resulting width function is eventually affine on each residue class of an effectively computable modulus. This is substantial partial progress for the original value question, not a closed formula for all heights and widths or explicit optimal coefficients at height four.

## The exact folded predicate

Fix height h≥3 and width n. Use the Chebyshev distance on coordinates (x,y) with 0≤x<n and 0≤y<h. Let B_x⊆{0,…,h−1} be the landmark mask of column x and set B_x=∅ outside the board. Put s_x=|B_x|, and denote the first and last nonempty landmark columns by L,R. Any resolving mask has L≤h−2 and R≥n−1−(h−2), because otherwise y=0 and y=h−1 at the corresponding end of the board cannot be distinguished. This is the end-column form of the known lower-bound observation in Allikvere §18.

Assume n≥4h−4; then any such mask has R−L≥2h−1. For a vertex in column x the maximum reported distance is

```math
\max(x-L,R-x).
```

Indeed the horizontal maximum is now at least h everywhere, so it dominates all vertical distances. If vertices in distinct columns x,z have equal profiles, these maxima coincide, forcing z=L+R−x. The equality partners are only these reflected columns; comparisons of two vertices in one column are always still required.

For distances d≥h the profile multiplicity is exactly s_(x−d)+s_(x+d), independent of the row. This is the far-shell count also used in Allikvere's upper construction (§17); the following reflection criterion extends it to arbitrary masks. Define

```math
A_t = s_t - s_{L+R-t}.
```

The difference of far-shell counts between x and z=L+R−x is A_(x−d)+A_(x+d). If every A_t is zero, all far-shell counts match. Otherwise, let q be the largest t with A_t nonzero. Its opposite p=L+R−q is the first nonzero index, and q>p. For x<z, the maximum distance from x to [p,q] is q−x, with the right endpoint strictly farther than the left. If q−x≥h, use d=q−x: then x+d=q and x−d=2x−q<p, so the far-shell counts differ. If q−x<h, the support of A is entirely within distance h−1 of x, so every far-shell difference vanishes.

Now let N_x(y) be the vector of the h multiplicities for distances 0,…,h−1 of vertex (x,y). This vector depends only on masks in the window from x−h+1 to x+h−1. We obtain the exact characterization:
1. In every actual column the h vectors N_x(y) are distinct.
2. For every actual reflected column pair x<z=L+R−x, require disjointness of the two sets of near vectors only if A is identically zero or q−x<h. If a partner column is outside the actual board, there is no pair to test.

Each condition is necessary and sufficient from the preceding comparisons, since all other cross-column pairs have different maxima. When q exists, only a bounded window near the reflection center can require tests in condition 2: q≥(L+R)/2, so q−x<h implies x>(L+R)/2−h. No assumption of symmetric masks or symmetric end multiplicity is made.

## Explicit finite automata and an exact algorithm

Fix the two endpoint gaps L and n−1−R from {0,…,h−2}; their possible values are independent of n. Encode the masks between L and R as a word of ordered pairs of masks read from the ends toward the center, with an optional final central mask. The left block of masks is read in its usual order, and the right block in reverse. The endpoint masks are nonempty; the fixed number of actual exterior zero masks plus infinite formal outside-board zeros are handled at the beginning. Their active/inactive status distinguishes actual vertices from padding. The weight of a pair is the sum of its two population counts, and its length contribution is two. A center mask contributes length one and its own population count.

Here is a finite-memory implementation, including the two global cases:
- **No unequal mirror counts.** Require equal population counts in every paired symbol. For each column and every actual reflected pair, check conditions 1 and 2 as soon as the necessary windows on both sides have been read. Away from the center this is a sliding window of 2h−1 paired symbols (tests delayed h−1 symbols). At the final center marker, take the last 2h paired symbols, append the center if needed, and assemble the overlapping left/right windows before finishing the pending tests. At the other boundary use the fixed actual exterior zero columns and, where necessary, padding on the shorter exterior tail. No tests for unavailable vertex columns are introduced.
- **Some unequal mirror counts.** Check condition 1 in the same scan. Keep the final 2h paired symbols buffered, a flag for whether there was a mismatch before this buffer, and the mismatch positions within the buffer. Require a mismatch somewhere. If an earlier mismatch exists, q lies at least h from the center on its right and all pairs automatically pass condition 2. Otherwise, q relative to the center is given by the first mismatch in the buffer. Every potentially ambiguous pair from condition 2 lies in the final h pairs. Its near windows are in the retained final 2h pairs, except for fixed exterior zero padding if the whole span was shorter than that memory. The actual tests therefore require no unbounded counter.

Both constructions use finitely many states depending only on h and the fixed endpoint gaps (a crude upper bound 2^{O(h²)} is enough, from 2h paired masks, local test delay and a finite number of flags). All transitions can be generated by enumerating the indicated masks and evaluating distance histograms on a fixed-size window. For a given n, take the cheapest accepted word at the required interior length n−L−(n−1−R), minimizing over the two automata and the gap choices. This is a finite min-plus transfer matrix algorithm; run one dynamic program per gap choice over the number of paired symbols, with the appropriate center parity. It uses O(n) arithmetic operations for fixed h. Small n below the stated threshold can instead be evaluated by finite enumeration (bounded solely by h). No promise of a practical runtime as h grows is made.

## Eventual quasi-affinity

For fixed h the attainable (width, weight) pairs in either automaton form a semilinear subset of nonnegative integer pairs. To see this, eliminate finitely many states to obtain a regular expression. Map each transition to its (length, weight) vector; finite union, componentwise addition, and arbitrary nonnegative sums preserve semilinear sets. For the last closure, if a particular linear component is used at least once, include its base once and thereafter allow its base and all its period vectors as generators; take the finite union over which components are used. The fixed exterior gaps shift the length coordinate.

In a linear component with some positive-length generators, choose a generator (ell,w) of least slope w/ell. Relative to the base, the scaled excess ell·weight−w·length is a nonnegative integer. For each attainable length residue modulo ell, choose a combination with the least excess. Adding copies of (ell,w) now attains that same excess at every sufficiently large length in the residue. Thus the minimum on that component is eventually affine on each attainable residue, and infinite on the others. Zero-length generators have nonnegative cost and can be omitted from minimization. A finite union of such components gives the assertion by taking a common modulus and, in each residue, the smallest eventual slope and then intercept. The slope is rational and the period and thresholds are computable from the regular expressions. Allikvere's Theorem 17.1 ensures the eventual answer is finite at every width. We do not assert that every residue has the same slope.

## Verification and novelty boundaries

The folded predicate is tested against direct Chebyshev multiset comparisons in `checks/check_king_fold.py`; the finite-state construction and eventual conclusion use the analytic argument above. Known: Chebyshev distance, prior far-shell envelope and fixed-height linear bounds, the square case and height-three exact solutions. New here: exact reflected-pair obstruction for arbitrary landmark counts, permitting the fixed-height exact optimization and eventual behavior. No earlier matching transfer for arbitrary heights was located in the original §19 text, source-ID/title search, or our earlier waves. No credit for the prior exact subfamilies. The separate attempted global exclusion of three landmarks is in Screens and is not included in the theorem.

## Companion: three landmarks never suffice when both dimensions are at least four

> **Prior work (verification campaign, 2026-12):** this companion statement is contained in Theorem 1.2 of O. Zelenskiy, I. Kovalska, V. Darmosiuk and Y. Smorzhevsky, *On the multiset dimension of rectangular king grids* (Zenodo record 23509363, created 20 October 2026), which proves $`\dim_m(P_h\boxtimes P_n)\ge 4`$ for all $`n\ge h\ge 3`$ by a non-computer argument. The SMT replay below is an alternative computer-assisted proof of the case treated here. The same paper's Theorem 1.1, $`\dim_m(P_h\boxtimes P_n)\ge\lceil n/(h-1)\rceil`$, improves the column-covering bound used in the first paragraph below.

This settles the specific possibility raised in Allikvere §12, not the general value classification. Write the grid as [0,M]×[0,N] in integer coordinates, M≥N≥3. The square case at dimension 4 is above and for larger squares is prior. Here is the exact quantified arithmetic proof for M>N.

Suppose three landmarks are selected. Each column must have one landmark within horizontal distance N−1: otherwise even the two extreme rows in that column are indistinguishable. Thus each landmark can cover at most 2N−1 columns and M+1≤3(2N−1), or M≤6N−4. Write u=a+b, v=a−b for the landmark at (a,b), with extrema u_−,u_+,v_−,v_+. Ordinary resolvability of adjacent edge pairs along the four sides gives the necessary inequalities

```math
u_- + v_- \le 0,\qquad u_- - v_+ \le 0,\qquad u_+ + v_+ \ge 2M,\qquad u_+ - v_- \ge 2N.
```

For example, on the top row an adjacent pair in columns x,x+1 has equal individual distance to (a,b) exactly for u−N≤x≤v+N−1. If the intersection of these intervals is nonempty but lies outside 0,…,M−1, at one end the extremal landmark must be one of the corresponding top corners; then the inequality u_+−v_−≥2N already holds. Otherwise an intersection would be an undistinguished adjacent pair. The bottom, left, and right sides use respectively [v,u−1], [−v,u−1], and [u−M,M−v−1] for their varying coordinate, with the same end-corner argument.

Order the three distinct landmarks lexicographically. For two distinct grid vertices in lexicographic order, equality of their three-element distance multisets holds iff one of the six permutations matches the three pairs of Chebyshev distances. That distance is max(|x−a|,|y−b|), expressible with linear comparisons and case expressions. The exact quantified formula asserts the parameter and boundary restrictions, and asserts nonexistence of such a colliding pair. The verifier `checks/verify_king_no_three.py` at argument `(> M N)` returns UNSAT over integer coordinates, with no numerical cutoff on M or N. The earlier more restrictive replay for N≥4 independently reached UNSAT at the same encoding. This is a supplementary computer-assisted result, not a pure geometric or mechanized proof.
