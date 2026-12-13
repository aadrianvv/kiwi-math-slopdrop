module

public import KiwiLean.P16a.CriticalPoolBudget
public import KiwiLean.P16a.CriticalPoolFinite

/-! Lower bound for the critical window above the square-root transition. -/

@[expose] public section
namespace KiwiLean.P16a
open Filter Real Topology
open scoped Nat.Prime

/-- A fixed deficit lower bound suffices uniformly in t. The same pool
works for every t in this range, only the sample size changes. -/
theorem critical_pool_uniform {c γ : ℝ} (hc : √2 < c) (_hγ : 1/2 < γ) (hγ' : γ < c^2/4) :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, 1 ≤ t →
      c ≤ log ((n:ℝ) / t) / √(log n * log (log n)) → (log n)^γ ≤ f (π n+t) n := by
  have hh := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_gt_atTop 0,hh.eventually_gt_atTop 1,
    hh.eventually (Critical.Pool.budgets hc hγ')] with n hn hL hb
  intro t ht hu
  change 1 < log n at hL
  obtain ⟨r,μ,hr,hm,hrm,he,hp,hs,hb⟩ := hb
  change (r:ℝ)*μ = log n at he
  change c ≤ log ((n:ℝ) / t) / Critical.Pool.W (log n) at hu
  rw [le_div_iff₀ (Critical.Pool.w_pos hL),log_div (by positivity)
    (Nat.cast_pos.mpr ht).ne'] at hu
  rw [rpow_def_of_pos (zero_lt_one.trans hL),mul_comm]
  apply Critical.finite_lower (μ := μ) (r := r) hn ht hr hm hrm he.le hp
  · exact le_sub_comm.mpr hu
  · exact hs.trans_eq he.symm
  · exact hb.trans_eq he.symm

/-- For limiting deficit c above √2 every exponent strictly between
one half and c²/4 is eventually attained. -/
theorem critical_pool_lower {c γ : ℝ} {t : ℕ → ℕ} (hc : √2 < c)
    (hγ : 1/2 < γ) (hγ' : γ < c^2/4)
    (ht : ∀ᶠ n in atTop, 1 ≤ t n ∧ π n + t n < n)
    (hu : Tendsto (fun n : ℕ => log ((n:ℝ) / t n) / √(log n * log (log n))) atTop (𝓝 c)) :
    ∀ᶠ n : ℕ in atTop, (log n)^γ ≤ f (π n+t n) n := by
  have hp := (sqrt_pos_of_pos (by norm_num)).trans hc
  have hs : √(4*γ) < c := (sqrt_lt' hp).mpr (by linarith)
  obtain ⟨c',hl,hh⟩ := exists_between (max_lt hc hs)
  obtain ⟨hc',hs'⟩ := max_lt_iff.mp hl
  have hγ'' : γ < c'^2/4 := by linarith only [(sqrt_lt' ((sqrt_pos_of_pos (by norm_num)).trans hc')).mp hs']
  filter_upwards [ht,hu.eventually_const_lt hh,critical_pool_uniform hc' hγ hγ'']
    with n hn hd hb
  exact hb _ hn.1 hd.le

end KiwiLean.P16a
