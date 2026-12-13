module

public import KiwiLean.P16a.GlobalLower
public import KiwiLean.P16a.CriticalPoolScale
public import KiwiLean.P16a.Transition
public import KiwiLean.P16a.DenseEquivalent

/-! Rounding an excess prescribed through its logarithmic deficit. -/

@[expose] public section
namespace KiwiLean.P16a.Subcritical
open Filter Real Asymptotics Topology
open scoped Nat.Prime
noncomputable section

def U (n t : ℕ) := log ((n:ℝ)/t)
def J (n : ℕ) := log (log n)
def W (n : ℕ) := √(log n*J n)
def rounded (n : ℕ) (x : ℝ) := ⌊(n:ℝ)/exp x⌋₊

theorem hL : Tendsto (fun n : ℕ => log n) atTop atTop :=
  tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))

theorem hJ : Tendsto J atTop atTop := tendsto_log_atTop.comp hL

theorem hW : Tendsto W atTop atTop := Critical.Pool.w_large.comp hL

theorem rounding {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : 0 ≤ x) (hxl : x ≤ log n) :
    1 ≤ rounded n x ∧ rounded n x ≤ n ∧ x ≤ U n (rounded n x) ∧
      U n (rounded n x) ≤ x+1 := by
  let t := rounded n x
  have hn' : 0 < (n:ℝ) := by positivity
  have ht : 1 ≤ t := Nat.floor_pos.mpr
    ((one_le_div (exp_pos x)).mpr ((le_log_iff_exp_le hn').mp hxl))
  have ht' : 0 < (t:ℝ) := by positivity
  have hf : (t:ℝ) ≤ n/exp x := Nat.floor_le (by positivity)
  have hc : (n:ℝ)/exp x < t+1 := Nat.lt_floor_add_one _
  refine ⟨ht,Nat.cast_le.mp (hf.trans (div_le_self hn'.le (one_le_exp_iff.mpr hx))),?_,?_⟩
  · rw [U,le_log_iff_exp_le (by change 0 < (n:ℝ)/t; positivity),le_div_iff₀ ht',mul_comm]
    exact (le_div_iff₀ (exp_pos _)).mp hf
  · rw [U,log_le_iff_le_exp (by change 0 < (n:ℝ)/t; positivity),div_le_iff₀ ht',exp_add]
    have h₁ : 1 ≤ (t:ℝ) := by exact_mod_cast ht
    have h₂ : (t:ℝ)+1 ≤ exp 1*t := by nlinarith [add_one_le_exp 1]
    exact ((div_le_iff₀ (exp_pos _)).mp (hc.le.trans h₂)).trans_eq (by ring)

theorem transition_input :
    (∀ᶠ n : ℕ in atTop, 1 ≤ rounded n (W n) ∧ rounded n (W n) ≤ n ∧
      W n ≤ U n (rounded n (W n)) ∧ U n (rounded n (W n)) ≤ W n+1) ∧
    Tendsto (fun n => U n (rounded n (W n)) / W n) atTop (𝓝 1) := by
  have hr : ∀ᶠ n : ℕ in atTop, 1 ≤ rounded n (W n) ∧ rounded n (W n) ≤ n ∧
      W n ≤ U n (rounded n (W n)) ∧ U n (rounded n (W n)) ≤ W n+1 := by
    filter_upwards [hL.eventually_gt_atTop 0,eventually_gt_atTop 0] with n hl hn
    refine rounding hn (sqrt_nonneg _) (sqrt_le_iff.mpr ⟨hl.le,?_⟩)
    rw [sq]
    exact mul_le_mul_of_nonneg_left (by unfold J; linarith [log_le_sub_one_of_pos hl]) hl.le
  refine ⟨hr,?_⟩
  have hup : Tendsto (fun n => 1+1/W n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ)) |>.div_atTop hW).const_add 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [hr,hW.eventually_gt_atTop 0] with n h hn
    exact (one_le_div hn).mpr h.2.2.1
  · filter_upwards [hr,hW.eventually_gt_atTop 0] with n h hn
    simpa [add_div,hn.ne'] using div_le_div_of_nonneg_right h.2.2.2 hn.le

/-- On indices where no counterexample was selected, use a deficit near √L.
It lies strictly between the quantile and transition scales. -/
theorem filler (D : ℝ) (hd : 0 < D) :
    ∀ᶠ n : ℕ in atTop, let t := rounded n √(log n)
      1 ≤ t ∧ t ≤ n ∧ D*J n ≤ U n t ∧ D*U n t ≤ W n := by
  have h := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).const_mul_left D
  filter_upwards [hL.eventually (h.bound zero_lt_one),hL.eventually_ge_atTop 1,
    hJ.eventually_ge_atTop ((2*D)^2),eventually_gt_atTop 0] with n hb hl hj hn
  have hl' : 0 < log n := zero_lt_one.trans_le hl
  have h₁ : 1 ≤ √(log n) := by simpa using sqrt_le_sqrt hl
  have h₂ : √(log n) ≤ log n := sqrt_le_iff.mpr ⟨hl'.le, by nlinarith⟩
  obtain ⟨ht,ht',hu,hu'⟩ := rounding hn (sqrt_nonneg _) h₂
  refine ⟨ht,ht',le_trans ?_ hu,?_⟩
  · rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, ← sqrt_eq_rpow,
      abs_of_nonneg (sqrt_nonneg _)] at hb
    exact (le_abs_self _).trans hb
  · have hh : 2*D ≤ √(J n) := by simpa only [sqrt_sq (show 0 ≤ 2*D by positivity)] using sqrt_le_sqrt hj
    rw [W,sqrt_mul hl'.le]
    exact le_trans (by linarith only [mul_le_mul_of_nonneg_left hu' hd.le,
      mul_le_mul_of_nonneg_left h₁ hd.le]) (mul_le_mul_of_nonneg_left hh (sqrt_nonneg _))

end
end KiwiLean.P16a.Subcritical
