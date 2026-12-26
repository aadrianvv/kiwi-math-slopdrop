import KiwiLean.S0003.CoverCentering
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Exact saddle cancellation for the continuum cover-time intensity.
No stochastic limit theorem is asserted by this scalar module. -/
namespace KiwiLean.S0003
open Filter Topology
noncomputable section

theorem saddle_intensity_identity (d : ℕ) (C b L x : ℝ)
    (hC : 0 < C) (hb : 0 < b)
    (he : b - (d : ℝ) * Real.log b = (d : ℝ) * L + Real.log C) :
    C * (b+x)^d * Real.exp ((d:ℝ)*L-(b+x)) =
      ((b+x)/b)^d * Real.exp (-x) := by
  have he' : (d:ℝ)*L-(b+x) = -Real.log C - (d:ℝ)*Real.log b - x := by linarith
  rw [he', Real.exp_sub, Real.exp_sub, Real.exp_neg, Real.exp_log hC,
    ← Real.log_pow, Real.exp_log (pow_pos hb d), div_pow, Real.exp_neg]
  field_simp [hC.ne', hb.ne']

theorem saddle_intensity_limit (d : ℕ) (hd : 0 < d)
    (C x : ℝ) (hC : 0 < C) (b : ℝ → ℝ)
    (hlarge : ∀ᶠ L in atTop, 1 ≤ b L)
    (he : ∀ᶠ L in atTop, b L - (d:ℝ) * Real.log (b L) = (d:ℝ)*L + Real.log C) :
    Tendsto (fun L => C * (b L+x)^d * Real.exp ((d:ℝ)*L-(b L+x)))
      atTop (𝓝 (Real.exp (-x))) := by
  have hdp : 0 < (d:ℝ) := by exact_mod_cast hd
  have hb : Tendsto b atTop atTop := by
    refine tendsto_atTop.2 fun K => ?_
    filter_upwards [hlarge, he, eventually_ge_atTop ((K-Real.log C)/(d:ℝ))] with L hL he hK
    have hl := Real.log_nonneg hL
    have hm := mul_nonneg hdp.le hl
    have hk := (div_le_iff₀ hdp).mp hK
    linarith
  have ht : Tendsto (fun L => (b L+x)/b L) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds.div_atTop hb : Tendsto (fun L => x/b L) atTop (𝓝 0)).const_add 1
    simp only [add_zero] at h
    apply h.congr'
    filter_upwards [hlarge] with L hL
    have hn : b L ≠ 0 := by linarith
    field_simp
  have hp := (ht.pow d).mul_const (Real.exp (-x))
  simp only [one_pow, one_mul] at hp
  apply hp.congr'
  filter_upwards [hlarge, he] with L hL hh
  exact (saddle_intensity_identity d C (b L) L x hC (by linarith) hh).symm

#print axioms saddle_intensity_identity
#print axioms saddle_intensity_limit
end
end KiwiLean.S0003
