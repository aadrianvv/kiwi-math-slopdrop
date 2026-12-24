import KiwiLean.P4b.RatePositive
import KiwiLean.P4b.RateRegularity
import KiwiLean.P4b.MidpointConsequence

/-! The stationary persistence theorem. Numerical evaluation at the
midpoint is *not* needed even for the full punctured-neighborhood
refutation; it is needed only for the signed bounds relative to 1/4. -/
namespace KiwiLean.P4b
open Real Set Filter
open scoped Topology
noncomputable section

universe u

def PuncturedGap (θ : ℝ → ℝ) : Prop :=
  ∃ c r : ℝ, 0 < c ∧ 0 < r ∧ r ≤ 1/4 ∧
    ∀ a : ℝ, 0 < |a-1/2| → |a-1/2| < r →
      c * |a-1/2| < |θ a - a*(1-a)| ∧ θ a ≠ a*(1-a)

structure PersistenceBounds (θ : ℝ → ℝ) : Prop where
  positive : PositiveRates θ
  strict : ∀ a : ℝ, 0 < a → a < 1/2 → θ (1-a) < θ a
  regular : LocallyLipschitzOn (Ioo (0:ℝ) 1) θ
  decrease : ∃ r k : ℝ, 0 < r ∧ r ≤ 1/4 ∧ 0 < k ∧ ∀ a b : ℝ,
      1/2-r < a → a < b → b < 1/2+r → k*(b-a) ≤ θ a - θ b
  refutation : PuncturedGap θ
  signed : θ (1/2) = 1/4 → QuarterGap θ

theorem punctured_gap {θ : ℝ → ℝ} (hc : LocallyLipschitzOn (Ioo (0:ℝ) 1) θ)
    (hq : θ (1/2) = 1/4 → QuarterGap θ) : PuncturedGap θ := by
  by_cases hm : θ (1/2) = 1/4
  · obtain ⟨k,r,hk,hr,hr',he⟩ := hq hm
    refine ⟨k/2,min r (k/2),by positivity,by positivity,(min_le_left _ _).trans hr',?_⟩
    intro a ha ha'
    let η := |a-1/2|
    have hlo := he η ⟨ha,lt_of_lt_of_le ha' (min_le_left _ _)⟩
    have hu : η < k/2 := lt_of_lt_of_le ha' (min_le_right _ _)
    have hη : 0 < η := ha
    have h₁ := mul_lt_mul_of_pos_right hu hη
    have h₂ := mul_pos hk hη
    change k/2 * η < _ ∧ _
    rcases lt_or_gt_of_ne (sub_ne_zero.mp (abs_pos.mp ha)) with hl | hl
    · have h : 1/2-η = a := by unfold η; rw [abs_of_neg (sub_neg.mpr hl)]; ring
      rw [← h]
      exact ⟨lt_of_lt_of_le (by linarith only [hlo.1,h₂,sq_nonneg η]) (le_abs_self _),
        hlo.2.2.1.ne'⟩
    have h : 1/2+η = a := by unfold η; rw [abs_of_pos (sub_pos.mpr hl)]; ring
    rw [← h]
    exact ⟨lt_of_lt_of_le (by linarith only [hlo.2.1,h₁]) (neg_le_abs _),hlo.2.2.2.ne⟩
  have hh : ContinuousAt θ (1/2) := hc.continuousOn.continuousAt
    (Ioo_mem_nhds (by norm_num) (by norm_num))
  have hg : ContinuousAt (fun a : ℝ ↦ |θ a - a*(1-a)| - |a-1/2|) (1/2) := by fun_prop
  have hp : (0:ℝ) < |θ (1/2) - 1/2*(1-1/2)| - |1/2-1/2| := by
    rw [sub_self,abs_zero,sub_zero]
    norm_num
    exact sub_ne_zero.mpr hm
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (hg (lt_mem_nhds hp))
  refine ⟨1,min r (1/4),zero_lt_one,by positivity,min_le_right _ _,?_⟩
  intro a ha ha'
  have hu : |a-1/2| < r := ha'.trans_le (min_le_left _ _)
  have he : |a-1/2| < |θ a - a*(1-a)| :=
    sub_pos.mp (hb (show a ∈ Metric.ball (1/2) r by rwa [Metric.mem_ball, Real.dist_eq]))
  exact ⟨by rwa [one_mul],sub_ne_zero.mp (abs_pos.mp (ha.trans he))⟩

theorem stationary_bounds {θ : ℝ → ℝ} (h : StationaryRates.{u} θ) :
    PersistenceBounds θ := by
  have ht := h.principle
  have hp := h.positive
  have hc := lipschitz ht hp
  have hq := quarter_gap ht hp
  exact ⟨hp,fun _ ha hb ↦ paired ht hp ha hb,hc,near_linear ht hp,punctured_gap hc hq,hq⟩

#print axioms punctured_gap
#print axioms stationary_bounds
end
end KiwiLean.P4b
