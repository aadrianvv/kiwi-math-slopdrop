import KiwiLean.R199.PrimeWords
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Greedy concentration on a bounded number of phase clusters

For any chosen radius and mass cutoff, remove a heavy arc until
none remains. Only the mass cutoff controls the number of labels.
One can therefore choose the radius *after* fixing the alphabet.
-/

namespace KiwiLean.R199.Dyadic

open Finset
noncomputable section

def near (f : Phase) (P : Finset ℕ) (u : ℂ) (t : ℝ) :=
  P.filter fun p => ‖1 + u*f.value p‖ ≤ t

def Light (f : Phase) (U : Finset ℕ) (t η : ℝ) : Prop :=
  ∀ u : ℂ, ‖u‖ = 1 → mass (near f U u t) ≤ η

private theorem center {u : ℂ} (unit : ‖u‖ = 1) :
    ∃ c : Circle, ∀ v : ℂ, ‖v - (c:ℂ)‖ = ‖1+u*v‖ := by
  have nz : u ≠ 0 := norm_ne_zero_iff.mp (by rw [unit]; norm_num)
  refine ⟨⟨-u⁻¹, Metric.mem_sphere.mpr (by rw [dist_zero_right, norm_neg, norm_inv, unit,
    inv_one])⟩, fun v => ?_⟩
  have he : u*(v - -u⁻¹) = 1+u*v := by
    rw [sub_neg_eq_add, mul_add, mul_inv_cancel₀ nz, add_comm]
  change ‖v - -u⁻¹‖ = _
  rw [← he, norm_mul, unit, one_mul]

theorem clusters {P : Finset ℕ} (f : Phase) (t : ℝ) {η : ℝ} (pos : 0 < η)
    (M : ℕ) (m : mass P ≤ M*η) :
    ∃ U ⊆ P, Light f U t η ∧ ∃ z : Fin M → Circle,
      ∀ p ∈ P, p ∉ U → ∃ i, ‖f.value p - (z i : ℂ)‖ ≤ t := by
  induction M generalizing P with
  | zero =>
    refine ⟨P, Subset.rfl, ?_, fun _ => 1, fun p hp hn => (hn hp).elim⟩
    intro u _
    have le : mass (near f P u t) ≤ mass P := mass_mono (filter_subset _ _)
    simp only [Nat.cast_zero, zero_mul] at m
    linarith
  | succ M ih =>
    by_cases small : Light f P t η
    · exact ⟨P, Subset.rfl, small, fun _ => 1, fun p hp hn => (hn hp).elim⟩
    unfold Light at small
    push Not at small
    obtain ⟨u, unit, heavy⟩ := small
    let B := near f P u t
    have sub : B ⊆ P := filter_subset _ _
    have left : mass (P \ B) ≤ M*η := by
      have decomp : mass (P \ B) + mass B = mass P := sum_sdiff sub
      change η < mass B at heavy
      rw [Nat.cast_succ, add_mul, one_mul] at m
      linarith
    obtain ⟨U, usub, light, z, keep⟩ := ih left
    obtain ⟨c, hc⟩ := center unit
    refine ⟨U, usub.trans sdiff_subset, light, Fin.cons c z, ?_⟩
    intro p hp notU
    by_cases h : p ∈ B
    · refine ⟨0, ?_⟩
      rw [Fin.cons_zero, hc]
      exact (mem_filter.mp h).2
    · obtain ⟨i, good⟩ := keep p (mem_sdiff.mpr ⟨hp, h⟩) notU
      exact ⟨i.succ, by rw [Fin.cons_succ]; exact good⟩

end
end KiwiLean.R199.Dyadic
