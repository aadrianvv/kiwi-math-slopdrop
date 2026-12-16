import KiwiLean.R552.ReversedModel

/-!
# Large-q logarithms, uniformly in the degree
-/

set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology
namespace KiwiLean.R552.Window
open Profile

variable {q d : ℕ} {z : ℝ}

theorem log_reference (hq : 0 < q) (hd : 0 < d) (hz : 0 < z) :
    z - z^2/q ≤ Real.log ((reference q d).eval z) ∧
      Real.log ((reference q d).eval z) ≤ z := by
  obtain ⟨hl,hu⟩ := series_bounds hd (Real.sqrt (z/q))
  rw [Real.sq_sqrt (by positivity)] at hl hu
  have hp : (0:ℝ) < q := by exact_mod_cast hq
  have ht : 0 < series d (Real.sqrt (z/q)) := lt_of_lt_of_le (by positivity) hl
  have he : z/q - (z/q)^2 ≤ Real.log (1+z/q) := by
    simpa only [one_mul,one_pow] using (trial_growth zero_le_one
      (show 0 ≤ z/q by positivity)).1
  rw [reference_value hq hd hz,Real.log_pow]
  constructor
  · have hh := he.trans (Real.log_le_log (by positivity) hl)
    exact (show z - z^2/q = (q:ℝ)*(z/q-(z/q)^2) by field_simp).le.trans
      (mul_le_mul_of_nonneg_left hh hp.le)
  · have hh := (Real.log_le_iff_le_exp ht).mpr hu
    exact (mul_le_mul_of_nonneg_left hh hp.le).trans_eq (mul_div_cancel₀ _ hp.ne')

theorem reference_limit {q d : ℕ → ℕ} (hq : Tendsto q atTop atTop)
    (hd : ∀ᶠ n in atTop, 0 < d n) (hz : 0 < z) :
    Tendsto (fun n => Real.log ((reference (q n) (d n)).eval z)) atTop (𝓝 z) := by
  have h₀ : Tendsto (fun n => z^2/(q n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hq)
  have hlo : Tendsto (fun n => z-z^2/(q n:ℝ)) atTop (𝓝 z) := by
    simpa only [sub_zero] using h₀.const_sub z
  have hh := (hq.eventually (eventually_gt_atTop 0)).and hd
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
    (hh.mono fun _ h => (log_reference h.1 h.2 hz).1)
    (hh.mono fun _ h => (log_reference h.1 h.2 hz).2)

#print axioms reference_limit
end KiwiLean.R552.Window
