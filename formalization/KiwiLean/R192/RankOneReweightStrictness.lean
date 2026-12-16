module

public import KiwiLean.R192.ResolventMonotonicity
public import KiwiLean.R192.RankTwoMixedDiscriminant
import Mathlib.Tactic.Module

@[expose] public section

/-! # Deterministic strictness for the rank-one resolvent update

The scalar denominator is itself positive, even when the rank-one
update has a negative coefficient. Its sign comes from the updated
positive quadratic form, not from a sign assumption on the coefficient.

R192, Proof §2, the two-slot difference in (5).
-/

namespace KiwiLean.R192.RankOneReweightStrictness

open Matrix ResolventMonotonicity
open MixedDiscriminantNormalized MixedDiscriminantPermutation RankTwoMixedDiscriminant
open scoped MatrixOrder
noncomputable section

variable {n : ℕ}

/-- The actual Sherman–Morrison denominator, in the vector convention
used by the reweighting. -/
def updateDenominator (L : Mat n) (c : ℝ) (v : Fin n → ℝ) : ℝ :=
  1 + c * (v ⬝ᵥ (L⁻¹ *ᵥ v))

private theorem det_isUnit_of_posDef {L : Mat n} (hL : L.PosDef) : IsUnit L.det :=
  (Matrix.isUnit_iff_isUnit_det _).mp hL.isUnit

private theorem matrix_mul_inverse_vector {L : Mat n} (hL : L.PosDef) (v : Fin n → ℝ) :
    L *ᵥ (L⁻¹ *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (det_isUnit_of_posDef hL),
    Matrix.one_mulVec]

private theorem update_mul_inverse_vector {L : Mat n} (hL : L.PosDef)
    (c : ℝ) (v : Fin n → ℝ) :
    (L + c • vecMulVec v v) *ᵥ (L⁻¹ *ᵥ v) = updateDenominator L c v • v := by
  rw [Matrix.add_mulVec, matrix_mul_inverse_vector hL, Matrix.smul_mulVec,
    Matrix.vecMulVec_mulVec, op_smul_eq_smul, smul_smul, updateDenominator, add_smul, one_smul]

/-- Positive definiteness of the original and updated matrices gives a
strictly positive denominator, with either sign of the update. -/
theorem updateDenominator_pos (L : Mat n) (c : ℝ) (v : Fin n → ℝ)
    (hL : L.PosDef) (hUpdate : (L + c • vecMulVec v v).PosDef) :
    0 < updateDenominator L c v := by
  by_cases hv : v = 0
  · subst v
    simp [updateDenominator]
  let w := L⁻¹ *ᵥ v
  have hw : w ≠ 0 := by
    intro zero
    have invert := matrix_mul_inverse_vector hL v
    change L *ᵥ w = v at invert
    rw [zero, Matrix.mulVec_zero] at invert
    exact hv invert.symm
  have z : 0 < v ⬝ᵥ w := by
    simpa [w] using hL.inv.dotProduct_mulVec_pos hv
  have test : 0 < w ⬝ᵥ ((L + c • vecMulVec v v) *ᵥ w) := by
    simpa using hUpdate.dotProduct_mulVec_pos hw
  rw [show (L + c • vecMulVec v v) *ᵥ w = updateDenominator L c v • v from
    update_mul_inverse_vector hL c v, dotProduct_smul, dotProduct_comm w v] at test
  exact pos_of_mul_pos_left test z.le

/-- Rank-one inversion with the genuine positive denominator. -/
theorem inverse_rankOne_update (L : Mat n) (c : ℝ) (v : Fin n → ℝ)
    (hL : L.PosDef) (hUpdate : (L + c • vecMulVec v v).PosDef) :
    (L + c • vecMulVec v v)⁻¹ =
      L⁻¹ - (c / updateDenominator L c v) • vecMulVec (L⁻¹ *ᵥ v) (L⁻¹ *ᵥ v) := by
  let N := L + c • vecMulVec v v
  let w := L⁻¹ *ᵥ v
  let d := updateDenominator L c v
  have hd : 0 < d := updateDenominator_pos L c v hL hUpdate
  have transposeInv : (L⁻¹)ᵀ = L⁻¹ := hL.inv.isHermitian.isSymm.eq
  have rowInv : v ᵥ* L⁻¹ = w := by
    rw [← Matrix.mulVec_transpose, transposeInv]
  have first : N * L⁻¹ = 1 + c • vecMulVec v w := by
    rw [show N = L + c • vecMulVec v v from rfl, add_mul, Matrix.smul_mul,
      Matrix.mul_nonsing_inv _ (det_isUnit_of_posDef hL), Matrix.vecMulVec_mul, rowInv]
  have second : N * vecMulVec w w = d • vecMulVec v w := by
    rw [Matrix.mul_vecMulVec, show N *ᵥ w = d • v from update_mul_inverse_vector hL c v,
      Matrix.smul_vecMulVec]
  change N⁻¹ = L⁻¹ - (c / d) • vecMulVec w w
  apply Matrix.inv_eq_right_inv
  rw [mul_sub, Matrix.mul_smul, first, second, smul_smul, div_mul_cancel₀ _ hd.ne',
    add_sub_cancel_right]

/-- Interval hypotheses from (5) ensure that both actual denominators
are positive definite. -/
theorem reweight_denominators_pos {a : ℝ} (ha : 0 < a) (X : Mat n) (v : Fin n → ℝ)
    (hx : 0 ≤ X) (hUpper : X + vecMulVec v v ≤ 1) :
    (denominator a X).PosDef ∧
      (denominator a X + (1 - a) • vecMulVec v v).PosDef := by
  have hV : 0 ≤ vecMulVec v v :=
    Matrix.PosSemidef.nonneg (by simpa using Matrix.posSemidef_vecMulVec_self_star v)
  have inc : X ≤ X + vecMulVec v v := le_add_of_nonneg_right hV
  have base := denominator_positive ha hx (inc.trans hUpper)
  have update := denominator_positive ha (hx.trans inc) hUpper
  rw [show denominator a (X + vecMulVec v v) =
    denominator a X + (1 - a) • vecMulVec v v by
      simp only [denominator, smul_add, add_assoc]] at update
  exact ⟨base, update⟩

/-- The exact rank-one reweighting difference in (5); the outer product
has the transformed vector and the coefficient has the literal scale a/d. -/
theorem reweight_rankOne_difference {a : ℝ} (ha : 0 < a) (haOne : a ≠ 1)
    (X : Mat n) (v : Fin n → ℝ) (hx : 0 ≤ X) (hUpper : X + vecMulVec v v ≤ 1) :
    reweight a (X + vecMulVec v v) - reweight a X =
      (a / updateDenominator (denominator a X) (1 - a) v) •
        vecMulVec ((denominator a X)⁻¹ *ᵥ v) ((denominator a X)⁻¹ *ᵥ v) := by
  let L := denominator a X
  let c : ℝ := 1 - a
  let d := updateDenominator L c v
  let w := L⁻¹ *ᵥ v
  let N := L + c • vecMulVec v v
  have changed : denominator a (X + vecMulVec v v) = N := by
    simp only [N, L, c, denominator, smul_add, add_assoc]
  have hpd := reweight_denominators_pos ha X v hx hUpper
  have pdL : L.PosDef := hpd.1
  have pdN : N.PosDef := hpd.2
  have hd : 0 < d := updateDenominator_pos L c v pdL pdN
  have hc : c ≠ 0 := sub_ne_zero.mpr (Ne.symm haOne)
  have difference : reweight a (X + vecMulVec v v) - reweight a X =
      c⁻¹ • (a • (L⁻¹ - N⁻¹)) := by
    simp only [reweight, ite_eq_right haOne, changed]
    change c⁻¹ • (1 - a • N⁻¹) - c⁻¹ • (1 - a • L⁻¹) = _
    module
  have inv_difference : L⁻¹ - N⁻¹ = (c / d) • vecMulVec w w := by
    rw [show N⁻¹ = L⁻¹ - (c / d) • vecMulVec w w from
      inverse_rankOne_update L c v pdL pdN]
    abel
  change _ = (a / d) • vecMulVec w w
  rw [difference, inv_difference, smul_smul, smul_smul]
  congr 1
  field_simp [hc, hd.ne']

/-- An eigenvector of the affine inverse would already be an
eigenvector of X. The assumption excludes every scalar multiple and
in particular the zero vector. -/
theorem resolvent_pair_independent {a : ℝ} (haOne : a ≠ 1)
    (X : Mat n) (v : Fin n → ℝ) (hL : (denominator a X).PosDef)
    (notEigen : ∀ t : ℝ, X *ᵥ v ≠ t • v) :
    LinearIndependent ℝ
      (![WithLp.toLp 2 v, WithLp.toLp 2 ((denominator a X)⁻¹ *ᵥ v)] :
        Fin 2 → EuclideanSpace ℝ (Fin n)) := by
  let L := denominator a X
  let w := L⁻¹ *ᵥ v
  have invert : L *ᵥ w = v := matrix_mul_inverse_vector hL v
  have hv : v ≠ 0 := by
    intro zero
    exact notEigen 0 (by simp [zero])
  have hc : (1 - a : ℝ) ≠ 0 := sub_ne_zero.mpr (Ne.symm haOne)
  apply linearIndependent_fin2.mpr
  constructor
  · intro hwZero
    have hw : w = 0 :=
      congrArg (fun x : EuclideanSpace ℝ (Fin n) => WithLp.ofLp x) hwZero
    rw [hw, Matrix.mulVec_zero] at invert
    exact hv invert.symm
  · intro t proportional
    have proportional' : t • w = v :=
      congrArg (fun x : EuclideanSpace ℝ (Fin n) => WithLp.ofLp x) proportional
    have image : L *ᵥ v = t • v := by
      conv_lhs => rw [← proportional', Matrix.mulVec_smul, invert]
    apply notEigen ((t - a) / (1 - a))
    funext i
    have identity := congrFun image i
    simp only [L, denominator, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul] at identity
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hc]
    linear_combination identity

/-- The slots of H in the two-parameter endpoint of (5): the marked
outer product, the reweighted matrix, and identities. -/
def comparisonSlots (p q : Fin n) (v : Fin n → ℝ) (B : Mat n) : Fin n → Mat n :=
  fun i => if i = p then vecMulVec v v else if i = q then B else 1

private theorem comparisonSlots_eq_update (p q : Fin n) (hpq : p ≠ q)
    (v w : Fin n → ℝ) (B : Mat n) :
    comparisonSlots p q v B = Function.update (twoSlots p q v w) q B := by
  funext i
  by_cases hi : i = q
  · subst i
    simp [comparisonSlots, Ne.symm hpq]
  · simp [comparisonSlots, twoSlots, hi]

/-- Subtracting the two H-values is exactly subtraction in the second
slot of the original normalized mixed discriminant. -/
theorem mixed_comparisonSlots_sub (p q : Fin n) (hpq : p ≠ q)
    (v : Fin n → ℝ) (B C : Mat n) :
    mixed (comparisonSlots p q v B) - mixed (comparisonSlots p q v C) =
      mixed (comparisonSlots p q v (B - C)) := by
  simp only [comparisonSlots_eq_update p q hpq v 0]
  apply sub_eq_iff_eq_add.mpr
  symm
  simp only [mixed, ← add_div, ← unnormalizedMixed_update_add, sub_add_cancel]

private theorem mixed_comparisonSlots_scaled (p q : Fin n) (hpq : p ≠ q)
    (v w : Fin n → ℝ) (s : ℝ) :
    mixed (comparisonSlots p q v (s • vecMulVec w w)) = s * mixed (twoSlots p q v w) := by
  have self : twoSlots p q v w q = vecMulVec w w := by simp [twoSlots, Ne.symm hpq]
  rw [comparisonSlots_eq_update p q hpq v w, ← self, mixed,
    unnormalizedMixed_update_smul, Function.update_eq_self, mul_div_assoc, ← mixed]

/-- Exact deterministic strictness for the bracket in (5), with its
actual fractional-linear reweighting. The randomness that produces such
an instance is separate from this result. -/
theorem eq5_difference_pos (p q : Fin n) (hpq : p ≠ q) {a : ℝ}
    (ha : 0 < a) (haOne : a ≠ 1) (X : Mat n) (v : Fin n → ℝ)
    (hx : 0 ≤ X) (hUpper : X + vecMulVec v v ≤ 1)
    (notEigen : ∀ t : ℝ, X *ᵥ v ≠ t • v) :
    0 < mixed (comparisonSlots p q v (reweight a (X + vecMulVec v v))) -
      mixed (comparisonSlots p q v (reweight a X)) := by
  let L := denominator a X
  let w := L⁻¹ *ᵥ v
  have hpd := reweight_denominators_pos ha X v hx hUpper
  have scalePos : 0 < a / updateDenominator L (1 - a) v :=
    div_pos ha (updateDenominator_pos L (1 - a) v hpd.1 hpd.2)
  have independent := resolvent_pair_independent haOne X v hpd.1 notEigen
  have positive : 0 < mixed (twoSlots p q v w) :=
    mixed_twoSlots_pos p q hpq (WithLp.toLp 2 v) (WithLp.toLp 2 w) independent
  rw [mixed_comparisonSlots_sub p q hpq, reweight_rankOne_difference ha haOne X v hx hUpper,
    mixed_comparisonSlots_scaled p q hpq]
  exact mul_pos scalePos positive

end
end KiwiLean.R192.RankOneReweightStrictness
