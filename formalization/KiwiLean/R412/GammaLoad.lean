import KiwiLean.R412.LoadedNet

/-!
# R412 §5: actual sum profile, actual exceptional weight

The extrema realizing the sum oscillation need not maximize every
individual difference. Sum the upper bounds before using retained
load on each actual range. A zero period has no exceptional labels.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412
open Threshold

variable {X J I : Type*} [Fintype J]

namespace Net

variable (N : Net X J)

theorem gamma_normalize (x y : X) :
    (N.gamma x - N.gamma y) * N.norm = ∑ j, (N.beta j x - N.beta j y) := by
  unfold gamma
  rw [← sub_div,div_mul_cancel₀ _ N.norm_pos.ne',← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem osc_gamma (F : Finset X) :
    oscillation F N.gamma * N.norm ≤ ∑ j, oscillation F (N.beta j) := by
  apply (le_div_iff₀ N.norm_pos).mp
  apply osc_le (div_nonneg (sum_nonneg fun _ _ => osc_nonnegative _ _) N.norm_pos.le)
  intro x hx y hy
  rw [le_div_iff₀ N.norm_pos,N.gamma_normalize]
  exact sum_le_sum fun _ _ => sub_le_osc _ hx hy

theorem weighted_osc_gamma (A : Family I X) {B : ℝ}
    (h : ∀ j, ∑ i ∈ A.labels, A.mass i * oscillation (A.points i) (N.beta j) ≤
      B * (N.beta j N.right - N.beta j N.left)) :
    ∑ i ∈ A.labels, A.mass i * oscillation (A.points i) N.gamma ≤ B * N.period := by
  apply le_of_mul_le_mul_right _ N.norm_pos
  calc
    _ = ∑ i ∈ A.labels, A.mass i * (oscillation (A.points i) N.gamma * N.norm) := by
      rw [sum_mul]
      exact sum_congr rfl fun _ _ => mul_assoc ..
    _ ≤ ∑ i ∈ A.labels, A.mass i * ∑ j, oscillation (A.points i) (N.beta j) :=
      sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (N.osc_gamma _) (A.nonnegative _ hi)
    _ = ∑ j, ∑ i ∈ A.labels, A.mass i * oscillation (A.points i) (N.beta j) := by
      simp only [mul_sum]
      exact sum_comm
    _ ≤ ∑ j, B * (N.beta j N.right - N.beta j N.left) := sum_le_sum fun j _ => h j
    _ = _ := by
      rw [← mul_sum, ← N.gamma_normalize,N.gamma_left,sub_zero,mul_assoc]
      rfl

end Net

namespace Threshold.Family

variable (A : Family I X) (W : RawNet X J) {s ε K : ℝ}

theorem gamma_load (hs : 0 ≤ s) (he : 0 < ε) (K : ℝ) :
    let N := A.net W hs he K
    ∑ i ∈ A.labels, A.mass i * oscillation (A.points i) N.gamma ≤ 100*K/ε * N.period :=
  (A.net W hs he K).weighted_osc_gamma A (A.full_load W hs he K)

theorem exceptional_mass (hs : 0 ≤ s) (he : 0 < ε) (hk : 0 ≤ K) :
    let N := A.net W hs he K
    ∑ i ∈ A.labels with N.period/2 < oscillation (A.points i) N.gamma, A.mass i ≤ 200*K/ε := by
  let N := A.net W hs he K
  change ∑ i ∈ A.labels with N.period/2 < oscillation (A.points i) N.gamma, A.mass i ≤ _
  rcases (N.gamma_nonneg N.right).eq_or_lt with h|h
  · have hP : N.period = 0 := h.symm
    have hz (x : X) : N.gamma x = 0 :=
      le_antisymm ((N.gamma_le x).trans hP.le) (N.gamma_nonneg x)
    have hnone : (A.labels.filter fun i => N.period/2 < oscillation (A.points i) N.gamma) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro i _
      rw [hP,zero_div,not_lt]
      exact osc_le le_rfl fun x _ y _ => by rw [hz,hz,sub_self]
    rw [hnone,sum_empty]
    positivity
  · apply (exceptional_weight A.labels A.mass (fun i => oscillation (A.points i) N.gamma)
      h A.nonnegative (fun _ _ => osc_nonnegative _ _) (A.gamma_load W hs he K)).trans
    exact le_of_eq (by ring)

end Threshold.Family

end KiwiLean.R412
