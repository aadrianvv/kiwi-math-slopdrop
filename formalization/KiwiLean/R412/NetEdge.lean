import KiwiLean.R412.SuppressionJump
import KiwiLean.R412.LabelVariation

/-!
# R412: the normalized sum has unit graph-edge jumps

Individual raw coordinate jumps at most 1/s are enough. Only the
profiles varying on this pair can contribute to the sum and their
count was derived from the coarse span.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412
open Threshold

variable {X J I : Type*}

theorem Net.direct_of_multiplicity [Fintype J] (N : Net X J) {S : Finset X} {x y : X}
    (hx : x ∈ S) (hy : y ∈ S) (hc : ((N.varying S).card : ℝ) ≤ N.norm)
    (hj : ∀ j, |N.beta j x - N.beta j y| ≤ 1) : N.direct x y 1 := by
  refine ⟨?_,hj⟩
  apply le_of_mul_le_mul_right _ N.norm_pos
  rw [← abs_of_pos N.norm_pos,← abs_mul,N.gamma_normalize,abs_of_pos N.norm_pos,one_mul]
  have he : ∑ j ∈ N.varying S, (N.beta j x - N.beta j y) =
      ∑ j, (N.beta j x - N.beta j y) := by
    refine sum_subset (subset_univ _) ?_
    intro j _ h
    apply abs_nonpos_iff.mp
    exact (abs_le_osc _ hx hy).trans (le_of_not_gt fun h' => h (mem_filter.mpr ⟨mem_univ _,h'⟩))
  rw [← he]
  exact (abs_sum_le_sum_abs ..).trans ((sum_le_sum (fun j _ => hj j)).trans
    (by simpa using hc))

namespace Threshold.Chain

variable {n : ℕ} {D ε s K Δ : ℝ} (C : Chain X n D) {A : Family I X} {x y : X}

theorem graph_step (hs : 0 < s) (he : 0 < ε) (K : ℝ) (A : Family I X)
    (hd : 1 ≤ Δ) (hnorm : 1000000 * Δ ≤ C.raw.norm)
    (hg : |C.ρ x - C.ρ y| ≤ D)
    (hj : ∀ j, |C.raw.value j x - C.raw.value j y| ≤ 1/s) :
    (C.net A hs.le he K).direct x y 1 := by
  let S : Finset X := {x,y}
  have hw : D ≤ 200*Δ*D :=
    le_mul_of_one_le_left C.unit_pos.le (by linarith)
  have hc : ∀ u ∈ S, ∀ v ∈ S, C.ρ v - C.ρ u ≤ 200*Δ*D := by
    intro u hu v hv
    have hl := abs_sub_le_iff.mp hg
    simp only [S,mem_insert,mem_singleton] at hu hv
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> linarith [C.unit_pos]
  have hh := (C.expanded he).label_count A hs.le he K hd hnorm hc
  apply (C.net A hs.le he K).direct_of_multiplicity (S := S) (by simp [S]) (by simp [S]) hh
  intro j
  have hd' := (A.marking C.raw.left (C.raw.value j.val)).beta_jump_bound hs.le he K
    (C.raw.value j.val x) (C.raw.value j.val y)
  exact hd'.trans ((mul_le_mul_of_nonneg_left (hj j.val) hs.le).trans (by rw [mul_one_div,
    div_self hs.ne']))

end Threshold.Chain

end KiwiLean.R412
