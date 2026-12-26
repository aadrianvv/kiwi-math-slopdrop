import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic

/-! Quadratic minimizer perturbation on an affine space. The estimate
controls the true difference of the minimizing energies by a quadratic
error, from variational stationarity and coercivity. This is the
energy-stability component of the capacity shape derivative. -/
namespace KiwiLean.S0003
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem quadratic_stationary_error
    (B₀ B₁ : H →ₗ[ℝ] H →ₗ[ℝ] ℝ) (W : Submodule ℝ H) (u v : H)
    (κ K δ : ℝ) (hκ : 0 < κ) (hK : 0 ≤ K) (hδ : 0 ≤ δ)
    (hdiff : v-u ∈ W)
    (horth₀ : ∀ w ∈ W, B₀ u w = 0)
    (horth₁ : ∀ w ∈ W, B₁ v w = 0)
    (hsym : ∀ x y, B₁ x y = B₁ y x)
    (hcoer : ∀ w ∈ W, κ*‖w‖^2 ≤ B₁ w w)
    (hpert : ∀ w ∈ W, |B₁ u w - B₀ u w| ≤ δ*K*‖w‖) :
    ‖v-u‖ ≤ δ*K/κ ∧
    0 ≤ B₁ u u - B₁ v v ∧
    B₁ u u-B₁ v v ≤ (δ*K)^2/κ := by
  let w := v-u
  have hw : w ∈ W := hdiff
  have hv : v = u+w := by simp [w,sub_eq_add_neg]
  have hwv : B₁ u w + B₁ w w = 0 := by
    have hh := horth₁ w hw
    rwa [hv,map_add, LinearMap.add_apply] at hh
  have hdiffE : B₁ u u-B₁ v v = B₁ w w := by
    have he := hsym w u
    rw [hv]
    simp only [map_add,LinearMap.add_apply]
    linarith
  have hh := hpert w hw
  rw [horth₀ w hw,sub_zero] at hh
  have hu : B₁ w w ≤ δ*K*‖w‖ := by
    have h := (abs_le.mp hh).1
    linarith
  have hl := hcoer w hw
  have hnorm : ‖w‖ ≤ δ*K/κ := by
    by_cases hz : ‖w‖=0
    · rw [hz]; positivity
    have hp : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg _) (fun h => hz h.symm)
    apply (le_div_iff₀ hκ).mpr
    apply (le_of_mul_le_mul_right _ hp)
    nlinarith only [hl,hu]
  refine ⟨hnorm,?_,?_⟩
  · rw [hdiffE]
    exact (mul_nonneg hκ.le (sq_nonneg _)).trans hl
  · rw [hdiffE]
    refine hu.trans ?_
    have h := mul_le_mul_of_nonneg_left hnorm (mul_nonneg hδ hK)
    convert h using 1
    ring

#print axioms quadratic_stationary_error
end
end KiwiLean.S0003
