module
public import KiwiLean.P16a.Quantile
public import KiwiLean.P16a.OmegaLimit
public import KiwiLean.P16a.OmegaUpper
public import KiwiLean.P16a.OmegaLower
public import KiwiLean.P16a.OmegaEquivalent

@[expose] public section
namespace KiwiLean.P16a
open Filter Real Asymptotics Topology
open scoped Nat.Prime

/-- The dense equivalent, including the endpoint c = 0. -/
theorem quantile_equivalent {t : ℕ → ℕ} {η c a : ℝ} (hη : 0 < η) (hc : 0 ≤ c)
    (ha : 1 ≤ a) (he : a * log a - a + 1 = c)
    (ht : ∀ᶠ n : ℕ in atTop, 1 ≤ t n ∧ (t n:ℝ) ≤ (1-η)*n)
    (hu : Tendsto (fun n : ℕ => log ((n:ℝ)/t n) / log (log n)) atTop (𝓝 c)) :
    (fun n : ℕ => (f (π n+t n) n:ℝ)) ~[atTop] (fun n : ℕ => a * log (log n)) := by
  apply omega_equivalent_of ha (omega_quantile_limit_of omega_upper omega_lower
    quantile_typical hη hc ha he ht hu)
  have hL := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht,quantile (show 0 < c+1 by positivity) hη,hu.eventually_lt_const
    (by linarith : c < c+1),hL.eventually_gt_atTop 1,eventually_gt_atTop 0]
    with n hn hq hu' hl hp
  change 1 < log n at hl
  have ht' : 0 < (t n:ℝ) := Nat.cast_pos.mpr hn.1
  refine hq _ ?_ hn.2
  rw [div_le_iff₀ (rpow_pos_of_pos (zero_lt_one.trans hl) _), mul_comm, ← div_le_iff₀ ht']
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_rpow (zero_lt_one.trans hl)]
  exact ((div_lt_iff₀ (log_pos hl)).mp hu').le

end KiwiLean.P16a
