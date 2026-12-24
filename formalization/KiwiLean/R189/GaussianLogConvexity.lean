module

public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Tactic.Module
public import KiwiLean.R189.LatticeGaussianPoisson

@[expose] public section
/-!
# R189: discrete Gaussian log-convexity

For genuine lattice pairs reindex by (x,y) ↦ (x+y,x). Writing u=x+y,
the sum of squared lengths is ‖u‖²/2 + 2‖x-u/2‖². At width √2·a
this produces a width-2a Gaussian in u with a width-a Gaussian
shifted by u/2 in the fibre. The maximum at zero bounds that fibre
uniformly and gives equation (3).

The folded-sum lemma is stated for arbitrary fibre centres, so the
same summation boundary can be used after other quadratic changes of
variables. No contraction inequality is asserted here.
-/

namespace KiwiLean.R189.GaussianLogConvexity

open KiwiLean.R189.LatticeWindings KiwiLean.R189.LatticeGaussianPoisson

noncomputable section

/-- Group lattice pairs by their sum, retaining the first coordinate in each fibre. -/
def sumAndFirst (A : Type*) [AddCommGroup A] : A × A ≃ A × A where
  toFun p := (p.1 + p.2, p.1)
  invFun p := (p.2, p.1 - p.2)
  left_inv := by
    rintro ⟨x, y⟩
    simp
  right_inv := by
    rintro ⟨u, x⟩
    simp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Completing squares with u = x + y. In particular u/2 need not be a lattice point. -/
theorem norm_sq_pair_midpoint (x y : E) :
    ‖x‖ ^ 2 + ‖y‖ ^ 2 =
      ‖x + y‖ ^ 2 / 2 + 2 * ‖x - (1 / 2 : ℝ) • (x + y)‖ ^ 2 := by
  have midpoint : x - (1 / 2 : ℝ) • (x + y) = (1 / 2 : ℝ) • (x - y) := by
    module
  rw [midpoint, norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
  nlinarith only [parallelogram_law_with_norm ℝ x y]

/-- The paired weight at width √2·a separates into width 2a and shifted width a. -/
theorem sqrt_two_width_pair {a : ℝ} (aPositive : 0 < a) (x y : E) :
    Real.exp (-(Real.pi / (Real.sqrt 2 * a) ^ 2) * ‖x‖ ^ 2) *
        Real.exp (-(Real.pi / (Real.sqrt 2 * a) ^ 2) * ‖y‖ ^ 2) =
      Real.exp (-(Real.pi / (2 * a) ^ 2) * ‖x + y‖ ^ 2) *
        Real.exp (-(Real.pi / a ^ 2) * ‖x - (1 / 2 : ℝ) • (x + y)‖ ^ 2) := by
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  have widthSquare : (Real.sqrt 2 * a) ^ 2 = 2 * a ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    _ = -(Real.pi / (2 * a ^ 2)) * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
      rw [widthSquare]
      ring
    _ = -(Real.pi / (2 * a ^ 2)) *
        (‖x + y‖ ^ 2 / 2 + 2 * ‖x - (1 / 2 : ℝ) • (x + y)‖ ^ 2) := by
      rw [norm_sq_pair_midpoint x y]
    _ = _ := by
      field_simp [aPositive.ne']
      ring

/-- Width s in the outer coordinate and width t around a fibre-dependent centre. -/
def shiftedPairWeight {L : Submodule ℤ E} (s t : ℝ) (centre : L → E)
    (p : L × L) : ℝ :=
  Real.exp (-(Real.pi / s ^ 2) * ‖(p.1 : E)‖ ^ 2) *
    Real.exp (-(Real.pi / t ^ 2) * ‖(p.2 : E) - centre p.1‖ ^ 2)

variable [FiniteDimensional ℝ E]

/-- The actual two-coordinate series converges; summing the shifted fibres first
gives the displayed folded sum, bounded by the product of centred masses. -/
theorem shiftedPairWeight_sums (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (centre : L → E) {s t : ℝ} (sPositive : 0 < s) (tPositive : 0 < t) :
    HasSum (shiftedPairWeight s t centre)
        (∑' u : L, Real.exp (-(Real.pi / s ^ 2) * ‖(u : E)‖ ^ 2) * theta L t (centre u)) ∧
      (∑' u : L, Real.exp (-(Real.pi / s ^ 2) * ‖(u : E)‖ ^ 2) * theta L t (centre u)) ≤
        theta L s 0 * theta L t 0 := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let outer (u : L) := Real.exp (-(Real.pi / s ^ 2) * ‖(u : E)‖ ^ 2)
  have outerSummable : Summable outer := by
    simpa only [outer, sub_zero] using
      summable_shifted_gaussian L (div_pos Real.pi_pos (pow_pos sPositive 2)) (0 : E)
  have row (u : L) : Summable fun x : L => shiftedPairWeight s t centre (u, x) :=
    (summable_shifted_gaussian L (div_pos Real.pi_pos (pow_pos tPositive 2)) (centre u)).mul_left
      (outer u)
  have rowSum (u : L) :
      (∑' x : L, shiftedPairWeight s t centre (u, x)) = outer u * theta L t (centre u) := by
    simp only [shiftedPairWeight, tsum_mul_left, outer, theta, shiftedGaussianMass]
  have foldedNonnegative (u : L) : 0 ≤ outer u * theta L t (centre u) :=
    mul_nonneg (Real.exp_nonneg _) (tsum_nonneg fun _ => Real.exp_nonneg _)
  have foldedBound (u : L) : outer u * theta L t (centre u) ≤ outer u * theta L t 0 :=
    mul_le_mul_of_nonneg_left (theta_le_at_origin L tPositive (centre u)) (Real.exp_nonneg _)
  have majorant : Summable fun u => outer u * theta L t 0 :=
    outerSummable.mul_right (theta L t 0)
  have foldedSummable : Summable fun u => outer u * theta L t (centre u) :=
    majorant.of_nonneg_of_le foldedNonnegative foldedBound
  have rowsSummable : Summable fun u : L => ∑' x : L, shiftedPairWeight s t centre (u, x) :=
    foldedSummable.congr fun u => (rowSum u).symm
  have pairSummable : Summable (shiftedPairWeight s t centre) :=
    (summable_prod_of_nonneg (f := shiftedPairWeight s t centre) fun _ =>
      mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)).mpr
      ⟨row, rowsSummable⟩
  have foldedEquality : (∑' p, shiftedPairWeight s t centre p) =
      ∑' u : L, outer u * theta L t (centre u) :=
    pairSummable.tsum_prod.trans (tsum_congr rowSum)
  refine ⟨foldedEquality ▸ pairSummable.hasSum, ?_⟩
  calc
    (∑' u : L, outer u * theta L t (centre u)) ≤ ∑' u : L, outer u * theta L t 0 :=
      foldedSummable.tsum_le_tsum foldedBound majorant
    _ = theta L s 0 * theta L t 0 := by
      rw [tsum_mul_right]
      simp only [outer, theta, shiftedGaussianMass, sub_zero]

/-- The literal sum by u = x + y in R189, after completing squares and
before replacing the translated masses by centred masses. -/
theorem theta_sqrt_two_sq_eq_folded (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {a : ℝ} (aPositive : 0 < a) :
    theta L (Real.sqrt 2 * a) 0 ^ 2 =
      ∑' u : L, Real.exp (-(Real.pi / (2 * a) ^ 2) * ‖(u : E)‖ ^ 2) *
        theta L a ((1 / 2 : ℝ) • (u : E)) := by
  let centre (u : L) : E := (1 / 2 : ℝ) • (u : E)
  let weight (x : L) := Real.exp (-(Real.pi / (Real.sqrt 2 * a) ^ 2) * ‖(x : E)‖ ^ 2)
  have widthPositive : 0 < Real.sqrt 2 * a :=
    mul_pos (Real.sqrt_pos.2 (by norm_num)) aPositive
  have weightSummable : Summable weight := by
    simpa only [weight, sub_zero] using
      summable_shifted_gaussian L (div_pos Real.pi_pos (pow_pos widthPositive 2)) (0 : E)
  have nonnegative : 0 ≤ weight := fun _ => Real.exp_nonneg _
  calc
    theta L (Real.sqrt 2 * a) 0 ^ 2 = ∑' p : L × L, weight p.1 * weight p.2 := by
      rw [pow_two (theta L (Real.sqrt 2 * a) 0)]
      simp only [theta, shiftedGaussianMass, sub_zero]
      exact weightSummable.tsum_mul_tsum weightSummable
        (weightSummable.mul_of_nonneg weightSummable nonnegative nonnegative)
    _ = ∑' p : L × L, shiftedPairWeight (2 * a) a centre (sumAndFirst L p) := by
      apply tsum_congr
      rintro ⟨x, y⟩
      change weight x * weight y = shiftedPairWeight (2 * a) a centre (x + y, x)
      simpa only [weight, shiftedPairWeight, centre, Submodule.coe_add] using
        sqrt_two_width_pair aPositive (x : E) (y : E)
    _ = ∑' p : L × L, shiftedPairWeight (2 * a) a centre p :=
      (sumAndFirst L).tsum_eq _
    _ = _ := (shiftedPairWeight_sums L centre (mul_pos (by norm_num : (0 : ℝ) < 2) aPositive) aPositive).1.tsum_eq

/-- R189, equation (3), for the same width convention as equations (1) and (2). -/
theorem gaussian_logConvexity_eq_three (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {a : ℝ} (aPositive : 0 < a) :
    theta L (Real.sqrt 2 * a) 0 ^ 2 ≤ theta L a 0 * theta L (2 * a) 0 := by
  rw [theta_sqrt_two_sq_eq_folded L aPositive, mul_comm (theta L a 0) (theta L (2 * a) 0)]
  exact (shiftedPairWeight_sums L (fun u => (1 / 2 : ℝ) • (u : E))
    (mul_pos (by norm_num : (0 : ℝ) < 2) aPositive) aPositive).2

end
end KiwiLean.R189.GaussianLogConvexity
