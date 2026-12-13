module
public import KiwiLean.P16a.Combined
public import KiwiLean.P16a.CriticalUpper
public import KiwiLean.P16a.CriticalLimitUpper
public import KiwiLean.P16a.CriticalLimitLower

@[expose] public section
namespace KiwiLean.P16a
open Filter Real Asymptotics Topology
open scoped Nat.Prime

/-- The full logarithmic equivalent, with no regularity assumption on the excess. -/
theorem log_equivalent {t : ℕ → ℕ} (ht : ∀ᶠ n in atTop, 1 ≤ t n ∧ π n+t n<n)
    (hk : Tendsto (fun n => ((π n+t n:ℕ):ℝ)/n) atTop (𝓝 0)) :
    (fun n => log (f (π n+t n) n)) ~[atTop] (fun n => logScale n (t n)) := by
  apply equivalent_of_close ht
  intro ε hε
  apply close_of_dense ht hk hε
  intro s hs hs' hu
  filter_upwards [critical_limit_lower hs hs' hu hε,
    critical_limit_upper_of_critical_upper critical_upper hs hu ε hε] with n hl hh
  change (1-ε)*logScale n (s n) ≤ _ at hl
  change _ ≤ (1+ε)*logScale n (s n) at hh
  unfold LogClose
  rw [abs_le]
  constructor <;> linarith

theorem prime_support_log {k : ℕ → ℕ} (ht : ∀ᶠ n in atTop, π n < k n)
    (hk : Tendsto (fun n => (k n:ℝ)/n) atTop (𝓝 0)) :
    (fun n => log (f (k n) n)) ~[atTop] (fun n => logScale n (k n - π n)) := by
  have hs : ∀ᶠ n in atTop, 1 ≤ k n - π n ∧ π n + (k n - π n) < n := by
    filter_upwards [ht, hk.eventually_lt_const zero_lt_one, eventually_gt_atTop 0] with n h hn hp
    have hu : k n < n := by
      exact_mod_cast (div_lt_one (Nat.cast_pos.mpr hp : (0:ℝ) < n)).mp hn
    omega
  have h := log_equivalent (t := fun n => k n - π n) hs
    (hk.congr' (by filter_upwards [ht] with n hn using by rw [Nat.add_sub_of_le hn.le]))
  apply h.congr_left
  filter_upwards [ht] with n hn using by rw [Nat.add_sub_of_le hn.le]

end KiwiLean.P16a
