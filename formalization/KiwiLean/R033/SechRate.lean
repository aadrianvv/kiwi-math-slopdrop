import KiwiLean.R033.SechCompact
import KiwiLean.R033.SechShift
import Mathlib.Analysis.Subadditive
/-! Unconditional existence of the exponential persistence rate for the
actual continuous stationary sech process. The Fekete/real-time argument
is adapted from P4b.LampertiRate; no value of the rate is postulated. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Filter MeasureTheory ProbabilityTheory Set Real KiwiLean.P4b KiwiLean.P4b.Gauss
open scoped ENNReal ProbabilityTheory Topology
theorem sech_supermul (L:PathLaw stationary) {s t:ℝ} (hs:0≤s) (ht:0≤t):
    survival L.samples L.μ s*survival L.samples L.μ t≤survival L.samples L.μ (s+t):=by
  rw [←sech_shift L s ht]
  have h1:=continuous_blocks L.gaussian L.mean (fun i j=>by rw [L.covar];exact (inv_pos.mpr (cosh_pos _)).le)
    L.meas (ae_of_all _ L.cont) (nonempty_Icc.mpr hs) (nonempty_Icc.mpr (le_add_of_nonneg_right ht : s≤s+t))
    (continuous_const (y:=(0:ℝ))) (continuous_const (y:=(0:ℝ)))
  refine h1.trans (measureReal_mono ?_);intro ω hω u hu;rcases le_total u s with hp|hp
  · exact hω.1 u ⟨hu.1,hp⟩
  · exact hω.2 u ⟨hp,hu.2⟩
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


theorem sech_rate_exists (L:PathLaw stationary):∃b:ℝ,0≤b ∧ Tendsto
    (fun s=>-log (survival L.samples L.μ s)/s) atTop (𝓝 b):=by
  let p:=survival L.samples L.μ
  have hu (s):p s≤1:=measureReal_le_one
  have hm:Antitone p:=fun s t h=>measureReal_mono (fun _ hw u hu=>hw u ⟨hu.1,hu.2.trans h⟩)
  obtain ⟨b,hb⟩:=rate_of_supermul (p:=p) (sech_survival_pos L) hu hm (sech_supermul L)
  refine ⟨b,ge_of_tendsto hb ?_,hb⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s hp
  exact div_nonneg (neg_nonneg.mpr (log_nonpos (sech_survival_pos L hp.le).le (hu s))) hp.le
#print axioms sech_rate_exists
end KiwiLean.R033
