module

public import Mathlib.RingTheory.Coprime.Basic
public import Mathlib.Tactic.Module
public import KiwiLean.R189.MatchedProjection
public import KiwiLean.R189.GaussianLogConvexity

@[expose] public section

/-!
# R189: the winding mass bound (11)

Bézout completes the primitive integer column (q,p) to determinant one.
The inverse also has integer entries, so this is a bijection on lattice
pairs. After completing the real quadratic form, the width in z is sX
and the width in y around -λz is B/X. The shifted-fibre bound from (3)
then gives the first inequality.

Poisson at B/X and B gives the exact ratio with a factor X⁻ʰ. The
reciprocal-width dual mass in the denominator is at least one because
the dual lattice contains zero. Dropping it proves the second bound.
This file does not estimate the integral in (10) or prove contraction.
-/

namespace KiwiLean.R189.WindingMassComparison

open MeasureTheory Module
open KiwiLean.R189.MatchedProjection KiwiLean.R189.LatticeWindings
open KiwiLean.R189.LatticeGaussianPoisson KiwiLean.R189.GaussianLogConvexity

noncomputable section

/-- Bézout supplies the second integer column with exactly determinant one. -/
theorem exists_unimodular_complement {q p : ℤ} (primitive : IsCoprime q p) :
    ∃ q' p' : ℤ, q * p' - p * q' = 1 := by
  obtain ⟨a, b, bezout⟩ := primitive
  refine ⟨-b, a, ?_⟩
  calc
    _ = a * q + b * p := by ring
    _ = 1 := bezout

/-- The determinant-one change of variables and its integer inverse,
defined on any additive commutative group and hence on the lattice itself. -/
def windingCoordinates (A : Type*) [AddCommGroup A] (q p q' p' : ℤ)
    (detOne : q * p' - p * q' = 1) : A × A ≃ A × A where
  toFun yz := (q • yz.1 + q' • yz.2, p • yz.1 + p' • yz.2)
  invFun vx := (p' • vx.1 - q' • vx.2, q • vx.2 - p • vx.1)
  left_inv := by
    rintro ⟨y, z⟩
    apply Prod.ext
    · change p' • (q • y + q' • z) - q' • (p • y + p' • z) = y
      calc
        _ = (q * p' - p * q') • y := by module
        _ = y := by rw [detOne, one_smul]
    · change q • (p • y + p' • z) - p • (q • y + q' • z) = z
      calc
        _ = (q * p' - p * q') • z := by module
        _ = z := by rw [detOne, one_smul]
  right_inv := by
    rintro ⟨v, x⟩
    apply Prod.ext
    · change q • (p' • v - q' • x) + q' • (q • x - p • v) = v
      calc
        _ = (q * p' - p * q') • v := by module
        _ = v := by rw [detOne, one_smul]
    · change p • (p' • v - q' • x) + p' • (q • x - p • v) = x
      calc
        _ = (q * p' - p * q') • x := by module
        _ = x := by rw [detOne, one_smul]

/-- The width-change factor X in (11). -/
def windingScale (B s τ : ℝ) (q p : ℤ) : ℝ :=
  Real.sqrt ((q : ℝ) ^ 2 + (B / s) ^ 2 * ((p : ℝ) - τ * (q : ℝ)) ^ 2)

theorem windingScale_sq (B s τ : ℝ) (q p : ℤ) :
    windingScale B s τ q p ^ 2 =
      (q : ℝ) ^ 2 + (B / s) ^ 2 * ((p : ℝ) - τ * (q : ℝ)) ^ 2 :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _)))

theorem windingScale_pos {B s τ : ℝ} (BPositive : 0 < B) (sPositive : 0 < s)
    {q p : ℤ} (primitive : IsCoprime q p) : 0 < windingScale B s τ q p := by
  unfold windingScale
  apply Real.sqrt_pos.2
  by_cases qZero : q = 0
  · have pNonzero : p ≠ 0 :=
      primitive.ne_zero_or_ne_zero.resolve_left (fun qNonzero => qNonzero qZero)
    have pRealNonzero : (p : ℝ) ≠ 0 := by exact_mod_cast pNonzero
    subst q
    simp only [Int.cast_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, sub_zero, zero_add]
    exact mul_pos (pow_pos (div_pos BPositive sPositive) 2) (sq_pos_of_ne_zero pRealNonzero)
  · have qRealNonzero : (q : ℝ) ≠ 0 := by exact_mod_cast qZero
    exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero qRealNonzero)
      (mul_nonneg (sq_nonneg _) (sq_nonneg _))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The actual weight for the lattice pair (v,x) in the source's E(τ). -/
def windingPairWeight {L : Submodule ℤ E} (B s τ : ℝ) (vx : L × L) : ℝ :=
  Real.exp (-Real.pi *
    (‖(vx.1 : E)‖ ^ 2 / B ^ 2 + ‖(vx.2 : E) - τ • (vx.1 : E)‖ ^ 2 / s ^ 2))

/-- The source's joint mass E(τ). This is a genuine series over L × L. -/
def windingJointMass (L : Submodule ℤ E) (B s τ : ℝ) : ℝ :=
  ∑' vx : L × L, windingPairWeight B s τ vx

variable [FiniteDimensional ℝ E]

/-- E(τ) converges before any reindexing. The fold over v is the exact sum
of ordinary width-B weights times width-s masses translated by τv. -/
theorem windingPairWeight_sum_by_v (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {B s : ℝ} (BPositive : 0 < B) (sPositive : 0 < s) (τ : ℝ) :
    HasSum (windingPairWeight (L := L) B s τ)
      (∑' v : L, Real.exp (-(Real.pi / B ^ 2) * ‖(v : E)‖ ^ 2) * theta L s (τ • (v : E))) := by
  have split : windingPairWeight (L := L) B s τ =
      shiftedPairWeight B s (fun v : L => τ • (v : E)) := by
    funext vx
    rw [windingPairWeight, shiftedPairWeight, ← Real.exp_add]
    congr 1
    simp only [div_eq_mul_inv]
    ring
  rw [split]
  exact (shiftedPairWeight_sums L (fun v => τ • (v : E)) BPositive sPositive).1

/-- The first comparison of (11) before dividing by Z.
After the actual integer reindex the outer variable is z, not y. -/
theorem windingJointMass_le (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {B s : ℝ} (BPositive : 0 < B) (sPositive : 0 < s) (τ : ℝ)
    {q p : ℤ} (primitive : IsCoprime q p) :
    let X := windingScale B s τ q p
    windingJointMass L B s τ ≤ theta L (B / X) 0 * theta L (s * X) 0 := by
  intro X
  have XPositive : 0 < X := windingScale_pos (τ := τ) BPositive sPositive primitive
  have XSquare : X ^ 2 = (q : ℝ) ^ 2 + (B / s) ^ 2 * ((p : ℝ) - τ * (q : ℝ)) ^ 2 :=
    windingScale_sq B s τ q p
  obtain ⟨q', p', detInt⟩ := exists_unimodular_complement primitive
  have detReal : (q : ℝ) * (p' : ℝ) - (p : ℝ) * (q' : ℝ) = 1 := by exact_mod_cast detInt
  obtain ⟨mix, completed⟩ := winding_quadratic_completion (E := E) (τ := τ)
    BPositive sPositive detReal
  let reindex : L × L ≃ L × L :=
    (Equiv.prodComm L L).trans (windingCoordinates L q p q' p' detInt)
  let centre (z : L) : E := -(mix • (z : E))
  have weights (zy : L × L) :
      windingPairWeight B s τ (reindex zy) = shiftedPairWeight (s * X) (B / X) centre zy := by
    obtain ⟨z, y⟩ := zy
    have reindexV : ((reindex (z, y)).1 : E) = (q : ℝ) • (y : E) + (q' : ℝ) • (z : E) := by
      change ((q • y + q' • z : L) : E) = _
      simp only [Submodule.coe_add, Submodule.coe_smul, Int.cast_smul_eq_zsmul]
    have reindexX : ((reindex (z, y)).2 : E) = (p : ℝ) • (y : E) + (p' : ℝ) • (z : E) := by
      change ((p • y + p' • z : L) : E) = _
      simp only [Submodule.coe_add, Submodule.coe_smul, Int.cast_smul_eq_zsmul]
    have square :
        ‖(q : ℝ) • (y : E) + (q' : ℝ) • (z : E)‖ ^ 2 / B ^ 2 +
          ‖((p : ℝ) • (y : E) + (p' : ℝ) • (z : E)) -
            τ • ((q : ℝ) • (y : E) + (q' : ℝ) • (z : E))‖ ^ 2 / s ^ 2 =
          X ^ 2 / B ^ 2 * ‖(y : E) + mix • (z : E)‖ ^ 2 +
            1 / (s ^ 2 * X ^ 2) * ‖(z : E)‖ ^ 2 := by
      rw [XSquare]
      exact completed (y : E) (z : E)
    rw [windingPairWeight, reindexV, reindexX, square, shiftedPairWeight, ← Real.exp_add]
    change _ = Real.exp (-(Real.pi / (s * X) ^ 2) * ‖(z : E)‖ ^ 2 +
      -(Real.pi / (B / X) ^ 2) * ‖(y : E) - centre z‖ ^ 2)
    rw [show (y : E) - centre z = (y : E) + mix • (z : E) from sub_neg_eq_add _ _]
    congr 1
    field_simp [BPositive.ne', sPositive.ne', XPositive.ne']
    ring
  have fold := shiftedPairWeight_sums L centre (mul_pos sPositive XPositive)
    (div_pos BPositive XPositive)
  calc
    _ = ∑' zy : L × L, windingPairWeight B s τ (reindex zy) := (reindex.tsum_eq _).symm
    _ = ∑' zy : L × L, shiftedPairWeight (s * X) (B / X) centre zy := tsum_congr weights
    _ = ∑' z : L, Real.exp (-(Real.pi / (s * X) ^ 2) * ‖(z : E)‖ ^ 2) *
        theta L (B / X) (centre z) := fold.1.tsum_eq
    _ ≤ theta L (s * X) 0 * theta L (B / X) 0 := fold.2
    _ = theta L (B / X) 0 * theta L (s * X) 0 := mul_comm _ _

/-- Zero alone contributes one to any centred lattice Gaussian. -/
theorem one_le_theta (L : Submodule ℤ E) [DiscreteTopology L] {s : ℝ} (sPositive : 0 < s) :
    1 ≤ theta L s 0 := by
  have summable := summable_shifted_gaussian L (div_pos Real.pi_pos (pow_pos sPositive 2)) (0 : E)
  have zeroTerm := summable.le_tsum (0 : L) (fun _ _ => Real.exp_nonneg _)
  simpa only [Submodule.coe_zero, sub_zero, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
    mul_zero, Real.exp_zero, theta, shiftedGaussianMass] using zeroTerm

private theorem discrete_integralDual (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    DiscreteTopology (integralDual L) := by
  let b := Free.chooseBasis ℤ L
  let : Finite (Free.ChooseBasisIndex ℤ L) := Module.Finite.finite_basis b
  let : Fintype (Free.ChooseBasisIndex ℤ L) := Fintype.ofFinite _
  rw [← dualAmbientBasis_span b]
  infer_instance

/-- Poisson at both widths cancels the covolume and leaves the exact
reciprocal-width denominator. Its omission in (11) is an inequality. -/
theorem theta_rescale_ratio_eq (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {B X : ℝ} (BPositive : 0 < B) (XPositive : 0 < X) :
    theta L (B / X) 0 / theta L B 0 =
      X ^ (-(Module.finrank ℝ E : ℤ)) *
        (theta (integralDual L) (X / B) 0 / theta (integralDual L) B⁻¹ 0) := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let : DiscreteTopology (integralDual L) := discrete_integralDual L
  have dualPositive : 0 < theta (integralDual L) B⁻¹ 0 :=
    zero_lt_one.trans_le (one_le_theta (integralDual L) (inv_pos.mpr BPositive))
  rw [gaussian_poisson_eq_one L (div_pos BPositive XPositive),
    gaussian_poisson_eq_one L BPositive, inv_div, zpow_neg, zpow_natCast, div_pow]
  field_simp [(ZLattice.covolume_pos L volume).ne', dualPositive.ne',
    pow_ne_zero _ BPositive.ne', pow_ne_zero _ XPositive.ne']

/-- Drop the reciprocal-width denominator, justified by the zero term. -/
theorem theta_rescale_ratio_le (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {B X : ℝ} (BPositive : 0 < B) (XPositive : 0 < X) :
    theta L (B / X) 0 / theta L B 0 ≤
      X ^ (-(Module.finrank ℝ E : ℤ)) * theta (integralDual L) (X / B) 0 := by
  let : DiscreteTopology (integralDual L) := discrete_integralDual L
  have dualAtLeastOne := one_le_theta (integralDual L) (inv_pos.mpr BPositive)
  have massNonnegative : 0 ≤ theta (integralDual L) (X / B) 0 :=
    tsum_nonneg fun _ => Real.exp_nonneg _
  rw [theta_rescale_ratio_eq L BPositive XPositive]
  exact mul_le_mul_of_nonneg_left (div_le_self massNonnegative dualAtLeastOne)
    (zpow_nonneg XPositive.le _)

/-- Both literal inequalities in R189 (11) with Z = θ_B(L) and the
source's exact positive width-change factor X. -/
theorem winding_mass_bound_eq_eleven (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {B s : ℝ} (BPositive : 0 < B) (sPositive : 0 < s) (τ : ℝ)
    {q p : ℤ} (primitive : IsCoprime q p) :
    let X := windingScale B s τ q p
    let Z := theta L B 0
    windingJointMass L B s τ / Z ≤ theta L (B / X) 0 / Z * theta L (s * X) 0 ∧
      theta L (B / X) 0 / Z * theta L (s * X) 0 ≤
        X ^ (-(Module.finrank ℝ E : ℤ)) * theta (integralDual L) (X / B) 0 * theta L (s * X) 0 := by
  intro X Z
  have XPositive : 0 < X := windingScale_pos (τ := τ) BPositive sPositive primitive
  have ZNonnegative : 0 ≤ Z := zero_le_one.trans (one_le_theta L BPositive)
  refine ⟨?_, ?_⟩
  · calc
      _ ≤ (theta L (B / X) 0 * theta L (s * X) 0) / Z :=
        div_le_div_of_nonneg_right (windingJointMass_le L BPositive sPositive τ primitive) ZNonnegative
      _ = _ := by ring
  · exact mul_le_mul_of_nonneg_right (theta_rescale_ratio_le L BPositive XPositive)
      (tsum_nonneg fun _ => Real.exp_nonneg _)

end
end KiwiLean.R189.WindingMassComparison
