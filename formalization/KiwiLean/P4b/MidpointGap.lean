import KiwiLean.P4b.LagVariation
import Mathlib.Topology.Compactness.Compact

/-! A common linear Hurst variation on each fixed compact interval of lags. -/
namespace KiwiLean.P4b
open Real Set Filter
open scoped Topology
noncomputable section

def lagWeight (m t : ℝ) : ℝ := min (t^2) 1 * exp (-m*t)
theorem weight_nonneg (m t : ℝ) : 0 ≤ lagWeight m t := by unfold lagWeight; positivity
theorem weight_pos (m : ℝ) {t : ℝ} (ht : 0 < t) : 0 < lagWeight m t := by
  unfold lagWeight; positivity

theorem hurst_mvt {a b t : ℝ} (ha : 0 < a) (hab : a < b) (ht : 0 ≤ t) :
    ∃ c ∈ Ioo a b, R b t - R a t = variation c t * (b-a) := by
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope (fun x ↦ R x t) (fun x ↦ variation x t) hab
    (fun x hx ↦ (hurst_deriv (ha.trans_le hx.1) ht).continuousAt.continuousWithinAt)
    (fun x hx ↦ hurst_deriv (ha.trans hx.1) ht)
  exact ⟨c,hc, ((eq_div_iff (sub_pos.mpr hab).ne').mp he).symm⟩

theorem lag_mvt {h u t : ℝ} (hh : 0 < h) (hu : 1 < u) (ht : 0 < t) :
    ∃ r ∈ Ioo t (u*t), R h (u*t) - R h t = speed h r * ((u-1)*t) := by
  have he : t < u*t := lt_mul_of_one_lt_left ht hu
  obtain ⟨r, hr, hq⟩ := exists_hasDerivAt_eq_slope (R h) (speed h) he
    (R_continuous hh).continuousOn (fun x hx ↦ dR hh (ht.trans hx.1))
  rw [sub_mul, one_mul]
  exact ⟨r,hr, ((eq_div_iff (sub_pos.mpr he).ne').mp hq).symm⟩

private def margin (z : ℝ × ℝ) : ℝ :=
  max (z.2^2) 1 * varQuot z.1 z.2 - (1/80)*exp (-(1/2)*z.2)

private theorem margin_equiv {h t : ℝ} (hh : 0 < h) (ht : 0 < t) :
    0 < margin (h,t) ↔ 1/80 * lagWeight (1/2) t < variation h t := by
  have hm : 0 < min (t^2) 1 := by positivity
  rw [margin, sub_pos, ← mul_lt_mul_iff_right₀ hm, ← mul_assoc, ← mul_assoc, min_mul_max]
  rw [variation_eq hh ht, mul_one, lagWeight]
  ring_nf

private theorem margin_midpoint {t : ℝ} (ht : 0 ≤ t) : 0 < margin (1/2,t) := by
  rcases ht.eq_or_lt with rfl | ht
  · norm_num [margin, varQuot_origin (by norm_num : (0:ℝ) < 1/2)]
  rw [margin_equiv (by norm_num) ht]
  have hp := weight_pos (1/2) ht
  unfold lagWeight at hp ⊢
  linarith only [midpoint ht.le, hp]

theorem midpoint_window (L : ℝ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1/4 ∧ ∀ h ∈ Ioo (1/2-ρ) (1/2+ρ),
      ∀ t ∈ Icc (0:ℝ) L, 0 < t → 1/80 * lagWeight (1/2) t ≤ variation h t := by
  let A := {z : ℝ × ℝ | 0 < margin z}
  have hs : ({1/2} : Set ℝ) ×ˢ Icc (0:ℝ) L ⊆ interior A := by
    rintro ⟨h,t⟩ ⟨hh,ht⟩
    obtain rfl : h = 1/2 := hh
    have hc : ContinuousAt margin (1/2,t) := by
      have := varQuot_continuous (p := (1/2,t)) (by norm_num)
      unfold margin
      fun_prop
    exact mem_interior_iff_mem_nhds.mpr (hc (lt_mem_nhds (margin_midpoint ht.1)))
  obtain ⟨U,V,ho,_,hsu,hsv,hsub⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_Icc isOpen_interior hs
  obtain ⟨δ,hδ,hd⟩ := Metric.isOpen_iff.mp ho _ (hsu (mem_singleton _))
  refine ⟨min δ (1/4), by positivity, min_le_right _ _, ?_⟩
  intro h hh t ht ht'
  have hu : h ∈ U := hd (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hh.1, hh.2, min_le_left δ (1/4:ℝ)])
  have he := interior_subset (hsub (show (h,t) ∈ U ×ˢ V from ⟨hu,hsv ht⟩))
  exact ((margin_equiv (by linarith [hh.1, min_le_right δ (1/4:ℝ)]) ht').mp he).le

theorem midpoint_gap (L : ℝ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1/4 ∧ ∀ a b : ℝ, 1/2-ρ < a → a < b → b < 1/2+ρ →
      ∀ t ∈ Icc (0:ℝ) L, (b-a)/80 * lagWeight (1/2) t ≤ R b t - R a t := by
  obtain ⟨ρ,hρ,hr,hw⟩ := midpoint_window L
  refine ⟨ρ,hρ,hr,?_⟩
  intro a b ha hab hb t ht
  rcases ht.1.eq_or_lt with rfl | ht'
  · simp [R_zero (show 0 < a by linarith), R_zero (show 0 < b by linarith), lagWeight]
  obtain ⟨c,hc,he⟩ := hurst_mvt (by linarith) hab ht.1
  have h := hw c ⟨ha.trans hc.1, hc.2.trans hb⟩ t ht ht'
  rw [he]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h (sub_pos.mpr hab).le)
  ring

#print axioms midpoint_gap
end
end KiwiLean.P4b
