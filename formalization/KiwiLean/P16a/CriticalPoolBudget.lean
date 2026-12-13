module

public import KiwiLean.P16a.CriticalPoolScale

/-! The leading constants for the number of supports and for the
first-moment bound after choosing the arity. -/

@[expose] public section
namespace KiwiLean.P16a.Critical.Pool
open Real Filter Topology

variable {c γ : ℝ}

private theorem log_cost (hc : 0 < c) :
    Tendsto (fun L => log (64*center c L)/log L) atTop (𝓝 (1/2)) := by
  have hh := (tendsto_log_atTop.const_div_atTop (log 64)).add (log_center hc)
  rw [zero_add] at hh
  refine hh.congr' ?_
  filter_upwards [(center_large hc).eventually_gt_atTop 0] with L hm
  rw [log_mul (by norm_num) hm.ne',add_div]

private theorem supply_cost (hc : 0 < c) :
    Tendsto (fun L => (log 2 + arity c L * log (64*center c L)) / W L)
      atTop (𝓝 (1/c)) := by
  have hh := (w_large.const_div_atTop (log 2)).add ((arity_scale hc).mul (log_cost hc))
  rw [zero_add,show 2/c*(1/2) = 1/c by ring] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with L hL
  have hl := log_pos hL
  have hw := w_pos hL
  field_simp

private theorem pool_cost (hc : 0 < c) :
    Tendsto (fun L => (center c L + arity c L + 1)/W L) atTop (𝓝 (c/2)) := by
  have hh := ((center_scale hc).add (arity_small hc)).add (w_large.const_div_atTop 1)
  simp only [add_zero,← add_div] at hh
  exact hh

private theorem moment_cost (hc : 0 < c) (γ : ℝ) :
    Tendsto (fun L => (center c L + arity c L + 1 + log 8 +
      arity c L * (log (64*center c L)+1+γ*log L-log (arity c L))) / W L)
      atTop (𝓝 (c/2+2/c*γ)) := by
  have hh := (((log_cost hc).add (tendsto_log_atTop.const_div_atTop 1)).add
    (tendsto_const_nhds (x := γ))).sub (log_arity hc)
  rw [show (1:ℝ)/2+0+γ-1/2 = γ by ring] at hh
  have ht := ((pool_cost hc).add (w_large.const_div_atTop (log 8))).add ((arity_scale hc).mul hh)
  rw [add_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with L hL
  have hl := log_pos hL
  have hw := w_pos hL
  field_simp

/-- Both costs are strictly below the available deficit cW. -/
theorem budgets (hc : √2 < c) (hγ : γ < c^2/4) :
    ∀ᶠ L : ℝ in atTop, ∃ (r : ℕ) (μ : ℝ),
      2 ≤ r ∧ 512 ≤ μ ∧ 2*(r:ℝ) ≤ μ ∧ (r:ℝ)*μ = L ∧ μ+r+1 ≤ L-c*W L ∧
      (L-c*W L) + log 2 + r*log (64*μ) ≤ L ∧
      μ+r+1 + (L-c*W L) + log 8 + r*(log (64*μ)+1+γ*log L-log r) ≤ L := by
  have hp : 0 < c := (sqrt_pos_of_pos (by norm_num)).trans hc
  have hc' : 2 < c^2 := by
    simpa only [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] using
      pow_lt_pow_left₀ hc (sqrt_nonneg _) (by decide : (2:ℕ) ≠ 0)
  have hc₁ : 1/c < c := (div_lt_iff₀ hp).mpr (by linarith)
  have hc₂ : c/2+2/c*γ < c := by
    rw [div_mul_eq_mul_div, ← lt_sub_iff_add_lt', div_lt_iff₀ hp]
    linarith only [hγ]
  have hrμ := ((arity_small hp).const_mul 2).eventually_lt (center_scale hp) (by linarith)
  filter_upwards [eventually_gt_atTop 1, (arity_large hp).eventually_ge_atTop 2,
    (center_large hp).eventually_ge_atTop 512, hrμ,
    (pool_cost hp).eventually_lt_const (by linarith : c/2 < c),
    scale_large.eventually_ge_atTop (2*c), (supply_cost hp).eventually_lt_const hc₁,
    (moment_cost hp γ).eventually_lt_const hc₂] with L hL hr hm hrm hb hW hs ht
  have hw := w_pos hL
  rw [← mul_div_assoc,div_lt_div_iff_of_pos_right hw] at hrm
  rw [div_lt_iff₀ hw] at hb hs ht
  rw [le_div_iff₀ hw] at hW
  exact ⟨arity c L,center c L,hr,hm,hrm.le,mul_div_cancel₀ _ (by positivity),
    by linarith only [hb,hW],by linarith only [hs],by linarith only [ht]⟩

end KiwiLean.P16a.Critical.Pool
