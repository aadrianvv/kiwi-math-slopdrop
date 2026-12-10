# Lean replay: Speyer's quadratic coefficient (P2a)

This is a **relative formalization** of both clauses of [quadratic.md](proofs/quadratic.md):
quadratic nonnegativity for finite matroids, and quadratic monotonicity
under connected minors when both grounds have at least two elements.
The Lean headline takes the numerical polynomial and the published
interfaces below as explicit arguments. It does not construct Speyer's
polynomial from equivariant K-theory, verify tropical intersections from
scratch, or address the proposed rank-six quartic.

## Checked in Lean

The inputs to the new argument are actual Mathlib matroids. The code
derives the single greedy pivot by comparing prefix ranks of the actual
deletion and contraction, checks all inserted root products (including the
pivot-last case), and calculates the signed tangent denominator for
every legal insertion. It identifies the full order sum by an actual
bijection of finite permutations. In particular,
`actual_global_quadratic_difference` has no root-compatibility,
cancellation, fixed-point matching, or mixed-sign premise. The equality
is between the three explicitly computed raw localization sums and the
mixed sum of the deletion's basis coefficient times the contraction's
quotient product. Lean also verifies the literal graded-block loop
test, extracts nonnegativity from natural fan-displacement
multiplicities, and checks both connected inductions and the quadratic
coefficient across products of components.

## External published interfaces

- **Diagonal evaluation `FSSDiagonal`:** Fink–Shaw–Speyer
  [§3.2 and Theorem 3.8](https://arxiv.org/html/2411.19521v2#S3.SS4),
  composed with [ordinary toric fixed-point localization](https://arxiv.org/abs/math/0703672).
  Their positive basis roots are `-a_i` on greedy basis indices and
  quotient roots are `a_i` on the complement, where `a_i=-z_i`.
  Quotient root 1 is the last coordinate of a coloop-free cone.
  The signed tangent factors in this convention are `a_{i+1}-a_i`.
  A connected ground of size at least two has positive global sign.
  If rank is below two the quadratic term is zero by the usual rank bound.
- **Mixed degree evaluation `FSSDisplacementDegree`:** Fink–Shaw–Speyer
  [Theorems 2.11 and 3.6](https://arxiv.org/html/2411.19521v2) identify
  the two factors with the effective cycles Berg(K) and the Cremona
  pullback of Berg²(D dual), respectively. On the common ground of
  size N, their localized factors have degrees N-r+1 and r-2, so the
  product has degree N-1 as required. The same degree is computed by
  fixed-point localization and by the generic fan-displacement sum.
  The multiplicity of each displaced pair is the product of its two
  zero/one flag weights and a nonnegative lattice index
  ([Jensen–Yu, Definition 2.4 and Proposition 2.7](https://arxiv.org/abs/1309.7064)).
  Lean checks the signed localization sum algebra and the nonnegativity
  after the equality of degree evaluations; the geometric equality,
  the displaced pairs and their lattice indices are not kernel-computed.
- **`SeriesParallelReduction` and `ComponentReduction`:** the standard
  connected decomposition when one minor disconnects
  ([Oxley, Proposition 7.1.16](https://www.math.ens.psl.eu/~benoist/refs/Oxley.pdf#page=270)),
  [Fink–Speyer's product and connection formulas](https://arxiv.org/html/1004.2403#S9),
  and the usual base cases and beta coefficient. The field assumptions
  here are equalities/factorizations and the linear coefficient property,
  not quadratic positivity.
- **`ConnectedMinorStep`:** the preserving step from the
  Brylawski–Seymour connected-minor theorem
  ([Oxley, Corollary 4.3.8](https://www.math.ens.psl.eu/~benoist/refs/Oxley.pdf#page=143)).
  The input records connectivity and minor inclusion only; the quadratic
  inequality along the step is a proved consequence.

The machine-checked statement is
`KiwiLean.Speyer.speyer_p2a_quadratic_from_displacement`. The inputs
above do not assume the new mixed localization, the quadratic
deletion–contraction inequality, or the headline conclusions. No
external finite search, `sorry`, or custom axiom is used.

## Reproduce

From the repository root, with the pinned Lake environment and mathlib:

```sh
bash formalization/replays/check-speyer-p2a.sh
```

The script builds the entry point, rechecks every supporting file with
warnings as errors, and prints the headline axiom dependencies.
