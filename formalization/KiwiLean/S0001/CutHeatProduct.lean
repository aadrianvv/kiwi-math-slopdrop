import KiwiLean.S0001.CutHeatStochastic
import KiwiLean.S0001.PairHitting
import Mathlib.LinearAlgebra.Matrix.Kronecker

open scoped BigOperators Matrix Matrix.Norms.Operator Kronecker
open Matrix NormedSpace Finset
noncomputable section
namespace KiwiLean.S0001.Cut

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! Product-chain generator and exact independent-product exponential. -/
def pairMass (w : V → ℝ) : V × V → ℝ := fun x ↦ w x.1 * w x.2

def pairFlow (w : V → ℝ) (a : V → V → ℝ) (x z : V × V) : ℝ :=
  (if x.2 = z.2 then a x.1 z.1 * w x.2 else 0) +
  (if x.1 = z.1 then a x.2 z.2 * w x.1 else 0)

def kronLeft : Matrix V V ℝ →ₐ[ℝ] Matrix (V × V) (V × V) ℝ where
  toFun A := A ⊗ₖ (1 : Matrix V V ℝ)
  map_one' := Matrix.one_kronecker_one
  map_mul' A B := by rw [← Matrix.mul_kronecker_mul, one_mul]
  map_zero' := Matrix.zero_kronecker _
  map_add' A B := Matrix.add_kronecker A B _
  commutes' r := by
    simp only [Algebra.algebraMap_eq_smul_one, Matrix.smul_kronecker, Matrix.one_kronecker_one]

def kronRight : Matrix V V ℝ →ₐ[ℝ] Matrix (V × V) (V × V) ℝ where
  toFun A := (1 : Matrix V V ℝ) ⊗ₖ A
  map_one' := Matrix.one_kronecker_one
  map_mul' A B := by rw [← Matrix.mul_kronecker_mul, one_mul]
  map_zero' := Matrix.kronecker_zero _
  map_add' A B := Matrix.kronecker_add _ A B
  commutes' r := by
    simp only [Algebra.algebraMap_eq_smul_one, Matrix.kronecker_smul, Matrix.one_kronecker_one]

lemma kronLeft_exp (A : Matrix V V ℝ) :
    NormedSpace.exp (A ⊗ₖ (1 : Matrix V V ℝ)) = NormedSpace.exp A ⊗ₖ (1 : Matrix V V ℝ) := by
  let L : Matrix V V ℝ →ₐ[ℝ] Matrix (V × V) (V × V) ℝ := kronLeft
  have hc : Continuous L := L.toLinearMap.continuous_of_finiteDimensional
  exact (NormedSpace.map_exp L hc A).symm

lemma kronRight_exp (A : Matrix V V ℝ) :
    NormedSpace.exp ((1 : Matrix V V ℝ) ⊗ₖ A) = (1 : Matrix V V ℝ) ⊗ₖ NormedSpace.exp A := by
  let R : Matrix V V ℝ →ₐ[ℝ] Matrix (V × V) (V × V) ℝ := kronRight
  have hc : Continuous R := R.toLinearMap.continuous_of_finiteDimensional
  exact (NormedSpace.map_exp R hc A).symm

lemma kron_commute (A B : Matrix V V ℝ) :
    Commute (A ⊗ₖ (1 : Matrix V V ℝ)) ((1 : Matrix V V ℝ) ⊗ₖ B) := by
  show _ = _
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  simp

/-- Exponential of the pair-chain generator factorizes exactly. -/
lemma heat_kronSum (D : Matrix V V ℝ) (t : ℝ) :
    heat (D ⊗ₖ (1 : Matrix V V ℝ) + (1 : Matrix V V ℝ) ⊗ₖ D) t =
      heat D t ⊗ₖ heat D t := by
  unfold heat
  have he : t • (-(D ⊗ₖ (1 : Matrix V V ℝ) + (1 : Matrix V V ℝ) ⊗ₖ D)) =
      (t • (-D)) ⊗ₖ (1 : Matrix V V ℝ) + (1 : Matrix V V ℝ) ⊗ₖ (t • (-D)) := by
    rw [Matrix.smul_kronecker, Matrix.kronecker_smul]
    have h1 : (-D) ⊗ₖ (1 : Matrix V V ℝ) = -(D ⊗ₖ (1 : Matrix V V ℝ)) := by
      exact map_neg (kronLeft : Matrix V V ℝ →ₐ[ℝ] Matrix (V × V) (V × V) ℝ) D
    have h2 : (1 : Matrix V V ℝ) ⊗ₖ (-D) = -((1 : Matrix V V ℝ) ⊗ₖ D) := by
      exact map_neg (kronRight : Matrix V V ℝ →ₐ[ℝ] Matrix (V × V) (V × V) ℝ) D
    rw [h1, h2, neg_add, smul_add]
  rw [he, Matrix.exp_add_of_commute _ _ (kron_commute _ _), kronLeft_exp, kronRight_exp,
    ← Matrix.mul_kronecker_mul]
  simp

lemma pairFlow_row_sum (w : V → ℝ) (a : V → V → ℝ) (x : V × V) :
    ∑ z, pairFlow w a x z = (∑ z, a x.1 z) * w x.2 + (∑ z, a x.2 z) * w x.1 := by
  rw [Fintype.sum_prod_type]
  simp only [pairFlow, Finset.sum_add_distrib]
  simp [Finset.sum_mul]

omit [Fintype V] in
lemma pairFlow_jump (w : V → ℝ) (a : V → V → ℝ) (hw : ∀ x, 0 < w x) :
    pairFlow w a = jumpFlow (pairMass w) (PairHitting.pairRates (fun x z ↦ a x z / w x)) := by
  funext x z
  unfold pairFlow pairMass jumpFlow PairHitting.pairRates
  have h1 := ne_of_gt (hw x.1)
  have h2 := ne_of_gt (hw x.2)
  by_cases hx : x.1 = z.1 <;> by_cases hy : x.2 = z.2 <;> simp [hx, hy] <;> field_simp [h1,h2, ne_of_gt (hw z.1), ne_of_gt (hw z.2)]

lemma pairLap_kronSum (w : V → ℝ) (a : V → V → ℝ) (hw : ∀ x, 0 < w x) :
    rateLap (pairMass w) (pairFlow w a) =
      rateLap w a ⊗ₖ (1 : Matrix V V ℝ) + (1 : Matrix V V ℝ) ⊗ₖ rateLap w a := by
  ext x z
  rcases x with ⟨i,j⟩
  rcases z with ⟨u,v⟩
  rw [Matrix.add_apply, Matrix.kronecker_apply, Matrix.kronecker_apply]
  unfold rateLap
  rw [pairFlow_row_sum]
  unfold pairMass pairFlow
  simp only [Prod.mk.injEq, Matrix.one_apply]
  have hi := ne_of_gt (hw i)
  have hj := ne_of_gt (hw j)
  by_cases h1 : i = u <;> by_cases h2 : j = v <;> simp [h1,h2] <;> field_simp [hi,hj, ne_of_gt (hw u), ne_of_gt (hw v)]
  all_goals ring

theorem independent_pair_heat (w : V → ℝ) (a : V → V → ℝ) (hw : ∀ x, 0 < w x)
    (t : ℝ) :
    heat (rateLap (pairMass w) (pairFlow w a)) t =
      heat (rateLap w a) t ⊗ₖ heat (rateLap w a) t := by
  rw [pairLap_kronSum w a hw, heat_kronSum]

theorem independent_pair_heat_entry (w : V → ℝ) (a : V → V → ℝ) (hw : ∀ x, 0 < w x)
    (t : ℝ) (x z : V × V) :
    heat (rateLap (pairMass w) (pairFlow w a)) t x z =
      heat (rateLap w a) t x.1 z.1 * heat (rateLap w a) t x.2 z.2 := by
  rw [independent_pair_heat w a hw]
  rfl


omit [Fintype V] [DecidableEq V] in
lemma pairMass_pos (w : V → ℝ) (hw : ∀ x, 0 < w x) : ∀ x, 0 < pairMass w x :=
  fun x ↦ mul_pos (hw x.1) (hw x.2)

omit [DecidableEq V] in
lemma pairMass_sum (w : V → ℝ) (hsum : ∑ x, w x = 1) : ∑ x, pairMass w x = 1 := by
  rw [Fintype.sum_prod_type]
  simp [pairMass, ← Finset.mul_sum, hsum]

omit [Fintype V] in
lemma pairFlow_nonneg (w : V → ℝ) (a : V → V → ℝ)
    (hw : ∀ x, 0 ≤ w x) (ha : ∀ x z, 0 ≤ a x z) : ∀ x z, 0 ≤ pairFlow w a x z := by
  intro x z
  unfold pairFlow
  apply add_nonneg <;> split <;> simp [mul_nonneg, ha, hw]

lemma pairFlow_col_sum (w : V → ℝ) (a : V → V → ℝ) (z : V × V) :
    ∑ x, pairFlow w a x z = (∑ x, a x z.1) * w z.2 + (∑ x, a x z.2) * w z.1 := by
  rw [Fintype.sum_prod_type]
  simp only [pairFlow, Finset.sum_add_distrib]
  simp [Finset.sum_mul]

lemma pairFlow_balanced (w : V → ℝ) (a : V → V → ℝ) (hb : balanced a) :
    balanced (pairFlow w a) := by
  intro z
  rw [pairFlow_row_sum, pairFlow_col_sum, hb z.1, hb z.2]

end KiwiLean.S0001.Cut
#print axioms KiwiLean.S0001.Cut.independent_pair_heat
