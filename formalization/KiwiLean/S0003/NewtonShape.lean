import KiwiLean.S0003.NewtonSurfaceCost

/-! Local Lipschitz controls needed by the displacement estimate. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped Topology
open scoped RealInnerProductSpace
namespace Newton
open Arrangement
open scoped ENNReal

variable {d : ℕ}

def Regular (h : Space d → ℝ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ x y, |h x-h y| ≤ K * ‖x-y‖

namespace Regular

variable {h : Space d → ℝ} (H : Regular h)
include H

lemma continuous : Continuous h := by
  obtain ⟨K,k,L⟩ := H
  have B : LipschitzWith ⟨K,k⟩ h := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq,dist_eq_norm]
    exact L x y
  exact B.continuous

lemma displacement_cont : Continuous (displacement h) :=
  H.continuous.smul continuous_id'

lemma shift_cont (δ : ℝ) : Continuous (shift (displacement h) δ) :=
  by
    have D := H.displacement_cont
    unfold shift
    fun_prop

lemma neg : Regular (-h) := by
  obtain ⟨K,k,L⟩ := H
  refine ⟨K,k,fun x y => ?_⟩
  rw [Pi.neg_apply,Pi.neg_apply,neg_sub_neg,abs_sub_comm]
  exact L x y

lemma add_const (b : ℝ) : Regular (fun x => h x + b) := by
  obtain ⟨K,k,L⟩ := H
  exact ⟨K,k,fun x y => by rw [add_sub_add_right_eq_sub];exact L x y⟩

lemma bound :
    ∃ M : ℝ, 0 < M ∧ (∀ x, ‖x‖ ≤ 2 → |h x| < M) ∧
      ∀ x y, ‖x‖ ≤ 2 → ‖y‖ ≤ 2 →
        ‖displacement h x - displacement h y‖ ≤ M*‖x-y‖ := by
  obtain ⟨K,k,L⟩ := H
  have B (x : Space d) (e : ‖x‖ ≤ 2) : |h x| ≤ |h 0| + K * 2 := by
    have D := L x 0
    rw [sub_zero] at D
    linarith [abs_sub_abs_le_abs_sub (h x) (h 0),mul_le_mul_of_nonneg_left e k]
  refine ⟨|h 0| + K*2 + K*2 + 1,by positivity,fun x e => by linarith [B x e],?_⟩
  intro x y X Y
  rw [show displacement h x - displacement h y = h x • (x-y) + (h x-h y) • y by
    unfold displacement;rw [smul_sub,sub_smul];abel]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
  have F := mul_le_mul_of_nonneg_right (B x X) (norm_nonneg (x-y))
  have J := mul_le_mul (L x y) Y (norm_nonneg _) (by positivity)
  linarith [norm_nonneg (x-y)]

end Regular
end Newton
end KiwiLean.S0003
