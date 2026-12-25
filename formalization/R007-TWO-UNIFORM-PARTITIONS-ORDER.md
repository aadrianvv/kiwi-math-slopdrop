# Two uniform partitions: sharp order without assuming a sharp coefficient

Let `r(n)` be the probability that two independent uniform partitions of
the **same** integer n are comparable by dominance. Write `g(2n)` for the
ordinary uniform graphical probability. At the positive exponent θ of the
actual continuously killed Gaussian reference, the target here is
`r(n) ≍ n^(−θ)` and, consequently, `r(2n) ≍ g(2n)^2`.
The two-sided comparison signs do **not** assert an asymptotic equivalent
or the existence of the ratio's limit.

## Upper: verified in Lean on the original probability

[ExactTrueComparableUpper](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/80105f89aed0b35b4bbd2494f0db293e7bba0b27/formalization/KiwiLean/R007/ExactTrueComparableUpper.lean)
gives the upper bound at the actual canonical stationary rate. No
assumption about positive early marks or convergence of their joint law
is needed here. Two late scalar reserves charge **two** independent
lattice atoms. The cost of the favorable low tolerance in each of two
independent reoriented wing pairs grows only polynomially in the allowed
loss; tail shells on the late slopes and the Durfee deviations absorb
both polynomials. Integrating over the two Durfee sides, then using the
genuine size normalizer and the diagonal tie correction, gives the
stated upper bound.

## Lower: local route requiring neither a full early marked limit nor an LLT under rare conditioning

Put M=temperature(n), s=M√M, L=⌊M/4⌋, and let d and e be the two
Durfee sides. Work on the square where each (side−M log 2)/√M lies
between −1 and 1. Its prior mass is bounded below away from zero without
requiring d=e or equal parity. All high comparisons start above the
**same** low cutoff L.

1. For a single true early wing pair the probability of passing every
   low cut is ≍ M^(−θ), by the ordinary Gibbs order. Under these cuts the
   sum of its two centered area marks is tight on the s-scale (the
   conditional ordinary area CLT). Their difference is the terminal cut.
   Its relative upper-tail tightness follows by the retained Gaussian
   terminal tilt, the true integer-coupling bound, and removing the soft
   Gaussian wall. Both individual marks therefore lie in a fixed box
   with at least half the low sign mass, by a union bound, **not** by
   independence after conditioning. The accepted normalized low tolerance
   is nonnegative; its actual last cut bounds it above by 16R when both
   marks have magnitude ≤R. The analogous second pair is independent
   **before** the two sizes are imposed. Thus the two-box cost is
   bounded below by a constant times M^(−2θ).

2. Along any realizable convergent sequence of these eight coordinates
   (two side deviations and the two triples), the genuinely double-pinned
   late price at every fixed mesh, multiplied by s², tends to the
   explicit Gaussian bridge price. Its lower bound for a unit inward
   margin is positive **uniformly in mesh cardinality**. A centered
   four-wing Cameron–Martin direction widens both comparisons while
   preserving both charges. On a given convergent sequence the size of
   the deterministic wall is bounded, so the common lower may depend
   on its limit, but not on the mesh. This uses
   `true_two_grid_price` and `true_grid_uniform_floor`, not an
   asymptotic for the sought full-cut event.

3. For each desired absolute tolerance ε, choose the fixed mesh fine
   enough that, eventually along the sequence, the normalized inward
   mesh price is ≤ the normalized full late price + ε.
   `cofinal_mesh_residual` retains **both integer atoms** in the price
   of observing a large oscillation. In particular it never divides an
   ordinary bad-path probability by a vanishing two-pin mass. Take ε
   less than half the lower floor from step 2. A subsequence contradiction
   on the compact set of *realized* observations upgrades this to a
   uniform positive lower c for the full late price multiplied by s².

4. Multiply that pointwise c/s² by the two actual early box costs and
   integrate over this central square. The raw ordered joint price is
   bounded below by a constant times M^(−2θ)/s². The two exact-size
   normalizers cost asymptotically const/s each. Finally M≍√n, and the
   ordinary unordered comparison probability differs from twice the
   ordered one by exactly the equality probability 1/|Partition(n)|,
   negligible at any fixed power. This proves the claimed order on paper.

## Scope of verification

At this checkpoint the **unconditional uniform upper** and the genuine
one-shape two-sided orders already have strict receipts. Finite lattice,
positive uniform mesh, cofinal residual, compactness, central Durfee
mass and original-law conversion ingredients have separate receipts.
The final combined native lower below the two original size pins and
the accepted terminal contrast binding are under replay. Do not assign
a full ranked badge on this note. To get a leading coefficient, rather
than an order, one must also integrate the *limiting* marked low law
against the late kernel, and establish the one-shape equivalent.
