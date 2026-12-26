import KiwiLean.S0003.Thinning
import KiwiLean.S0003.SeparatedWeights

/-! A finite moment comparison using only separated joint probabilities
and a single additional neighbour. The degree enters linearly. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped Topology

namespace Mesh
variable {α Ω : Type*} [LinearOrder α] [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] (G : Mesh α)

lemma fringe_size {D : ℝ} (degree : ∀ i, ((G.around i).card:ℝ) ≤ D) (t : Finset α) :
    ((G.fringe t).card:ℝ) ≤ t.card*D := by
  apply le_trans _ (G.shell_size degree t)
  exact Nat.cast_le.mpr (Finset.card_le_card ((Finset.sdiff_subset).trans
    Finset.inter_subset_left))

theorem factorial_bound {A : α → Set Ω} {p : α → ℝ} (k : ℕ)
    {D e r : ℝ} (degree : ∀ i, ((G.around i).card:ℝ) ≤ D)
    (dn : 0 ≤ D) (en : 0 ≤ e) (rn : 0 ≤ r)
    (separated : ∀ t ∈ G.layer k, |P.real (joint A t) - ∏ i ∈ t, p i| ≤ e)
    (extra : ∀ t ∈ G.layer k, ∀ j ∈ G.fringe t, P.real (joint A (insert j t)) ≤ r) :
    |moment P (G.keep A) G.sites k - G.symmetric p k| ≤
      (G.sites.card:ℝ)^k*(k*D*r+e) := by
  have E (t : Finset α) (h : t ∈ G.layer k) :
      |P.real (joint (G.keep A) t) - ∏ i ∈ t, p i| ≤ k*D*r+e := by
    apply (abs_sub_le _ (P.real (joint A t)) _).trans
    apply add_le_add _ (separated t h)
    apply (G.loss_bound (G.layer_mem.mp h).2 (extra t h)).trans
    apply mul_le_mul_of_nonneg_right _ rn
    rw [←(G.layer_mem.mp h).1.2]
    exact G.fringe_size degree t
  rw [G.kept_moment,symmetric,←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum E).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast G.layer_size k) (by positivity)

end Mesh
end KiwiLean.S0003
