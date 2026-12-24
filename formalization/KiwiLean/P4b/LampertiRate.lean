import KiwiLean.P4b.LampertiSurvival
import Mathlib.Analysis.Subadditive
import Mathlib.Analysis.SpecificLimits.Basic

/-! The continuous stationary persistence exponent exists; no persistence
limit theorem for Gaussian processes is used as an input. -/
namespace KiwiLean.P4b.LampertiLaw
open Filter MeasureTheory ProbabilityTheory Set Real Gauss
open scoped Topology

private theorem rate_of_supermul {p : ℝ → ℝ}
    (hp : ∀ {s}, 0 ≤ s → 0 < p s) (hu : ∀ s, p s ≤ 1) (hm : Antitone p)
    (hs : ∀ {s t}, 0 ≤ s → 0 ≤ t → p s * p t ≤ p (s+t)) :
    ∃ a : ℝ, Tendsto (fun s ↦ -log (p s) / s) atTop (𝓝 a) := by
  let u := fun n : ℕ ↦ -log (p n)
  have hsub : Subadditive u := by
    intro m n
    have hh := log_le_log (mul_pos (hp (Nat.cast_nonneg m)) (hp (Nat.cast_nonneg n)))
      (hs (Nat.cast_nonneg m) (Nat.cast_nonneg n))
    rw [log_mul (hp _).ne' (hp _).ne'] at hh
    · simp only [u,Nat.cast_add]
      linarith
    all_goals positivity
  have hb : BddBelow (range fun n : ℕ ↦ u n / n) := by
    refine ⟨0,?_⟩
    rintro _ ⟨n,rfl⟩
    exact div_nonneg (neg_nonneg.mpr (log_nonpos (hp (Nat.cast_nonneg n)).le (hu _)))
      (Nat.cast_nonneg _)
  have hh := hsub.tendsto_lim hb
  have hx (w : ℝ → ℕ) (hw : Tendsto w atTop atTop)
      (hq : Tendsto (fun s ↦ (w s : ℝ) / s) atTop (𝓝 1)) :
      Tendsto (fun s ↦ u (w s) / s) atTop (𝓝 hsub.lim) := by
    have hc := (hh.comp hw).mul hq
    rw [mul_one] at hc
    refine hc.congr' ?_
    filter_upwards [hw.eventually (eventually_gt_atTop 0)] with s h0
    have hpos : (w s : ℝ) ≠ 0 := by exact_mod_cast h0.ne'
    change u (w s) / (w s : ℝ) * ((w s : ℝ) / s) = _
    rw [← mul_div_assoc,div_mul_cancel₀ _ hpos]
  refine ⟨hsub.lim,tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (hx Nat.floor tendsto_nat_floor_atTop tendsto_nat_floor_div_atTop)
    (hx Nat.ceil tendsto_nat_ceil_atTop tendsto_nat_ceil_div_atTop) ?_ ?_⟩
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with s hs'
    exact div_le_div_of_nonneg_right (neg_le_neg (log_le_log (hp hs') (hm (Nat.floor_le hs')))) hs'
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with s hs'
    exact div_le_div_of_nonneg_right
      (neg_le_neg (log_le_log (hp (Nat.cast_nonneg _)) (hm (Nat.le_ceil s)))) hs'

theorem exists_rate {h : ℝ} (L : LampertiLaw h) (hh : 0 < h) (hh' : h < 1) :
    ∃ a : ℝ, HasRate L.samples L.μ a := by
  have hm : Antitone (survival L.samples L.μ) := by
    intro s t hst
    exact measureReal_mono (fun _ hw u hu ↦ hw u ⟨hu.1,hu.2.trans hst⟩)
  obtain ⟨a,ha⟩ := rate_of_supermul (p := survival L.samples L.μ)
    (L.survival_pos hh hh') (fun _ ↦ measureReal_le_one) hm (L.supermul hh hh')
  exact ⟨a,(eventually_ge_atTop (0:ℝ)).mono fun _ ht ↦ L.survival_pos hh hh' ht,ha⟩

#print axioms exists_rate
end KiwiLean.P4b.LampertiLaw
