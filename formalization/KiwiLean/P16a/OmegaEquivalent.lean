module

public import KiwiLean.P16a.QuantileRank
public import Mathlib.Data.Nat.Log
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

/-! Transfer from the rank limit to the dense prime-support equivalent. -/
@[expose] public section
namespace KiwiLean.P16a
open Filter Real Asymptotics Topology
open scoped Nat.Prime

private lemma binary_cost {r : ℕ} (hr : 0 < r) :
    (Nat.clog 2 (4*r):ℝ) ≤ 3 + log r/log 2 := by
  let d := Nat.clog 2 (4*r)
  have he : (2:ℝ)^d.pred < 4*r := by
    exact_mod_cast Nat.pow_pred_clog_lt_self (by decide : 1 < 2) (by omega : 1 < 4*r)
  have hh := log_lt_log (by positivity) he
  rw [log_pow,log_mul (by norm_num) (by positivity),
    show (4:ℝ) = 2^2 by norm_num,log_pow,Nat.cast_ofNat] at hh
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have hd : (d:ℝ) ≤ d.pred + (1:ℝ) := by exact_mod_cast (show d ≤ d.pred + 1 by rw [Nat.pred_eq_sub_one]; omega)
  change (d:ℝ) ≤ _
  rw [← sub_le_iff_le_add',le_div_iff₀ h₂]
  linarith only [hh,mul_le_mul_of_nonneg_right hd h₂.le]

private lemma rank_squeeze {a : ℝ} {J : ℕ → ℝ} {r F : ℕ → ℕ}
    (ha : 0 < a) (hj : Tendsto J atTop atTop)
    (hl : Tendsto (fun n => (r n:ℝ)/J n) atTop (𝓝 a))
    (hb : ∀ᶠ n in atTop, r n - 1 ≤ F n ∧ F n ≤ r n+1+Nat.clog 2 (4*r n)) :
    Tendsto (fun n => (F n:ℝ)/J n) atTop (𝓝 a) := by
  have hr : Tendsto (fun n => (r n:ℝ)) atTop atTop := by
    refine (hl.pos_mul_atTop ha hj).congr' ?_
    filter_upwards [hj.eventually_gt_atTop 0] with n hn
    exact div_mul_cancel₀ _ hn.ne'
  have hg : Tendsto (fun n => log (r n) / J n) atTop (𝓝 0) := by
    have hh := (isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hr).mul hl
    rw [zero_mul] at hh
    refine hh.congr' ?_
    filter_upwards [hr.eventually_gt_atTop 0] with n hn
    change log (r n) / (r n:ℝ) * ((r n:ℝ)/J n) = _
    rw [← mul_div_assoc,div_mul_cancel₀ _ hn.ne']
  have hc (x : ℝ) := (tendsto_const_nhds (x := x)).div_atTop hj
  have hlo := hl.sub (hc 1)
  have hhi := (hl.add (hc 4)).add (hg.div_const (log 2))
  rw [sub_zero] at hlo
  rw [zero_div,add_zero,add_zero] at hhi
  apply hlo.squeeze' hhi
  · filter_upwards [hb,hj.eventually_gt_atTop 0] with n h hn
    have h' : (r n:ℝ) ≤ F n + (1:ℝ) := by exact_mod_cast Nat.le_add_of_sub_le h.1
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) hn.le
  · filter_upwards [hb,hj.eventually_gt_atTop 0,hr.eventually_gt_atTop 0] with n h hn hpos
    have h' : (F n:ℝ) ≤ (r n:ℝ) + 1 + Nat.clog 2 (4*r n) := by exact_mod_cast h.2
    rw [div_right_comm (log (r n)),← add_div,← add_div]
    exact div_le_div_of_nonneg_right
      (by linarith only [h',binary_cost (Nat.cast_pos.mp hpos)]) hn.le

/-- A rank of order a log log n makes the additive binary overhead negligible. -/
theorem omega_equivalent_of {t : ℕ → ℕ} {a : ℝ} (ha : 1 ≤ a)
    (hlim : Tendsto (fun n : ℕ => (omegaQuantile n (t n):ℝ) / log (log n)) atTop (𝓝 a))
    (hb : ∀ᶠ n : ℕ in atTop, let r := omegaQuantile n (t n)
      r - 1 ≤ f (π n+t n) n ∧ f (π n+t n) n ≤ r+1+Nat.clog 2 (4*r)) :
    (fun n : ℕ => (f (π n+t n) n:ℝ)) ~[atTop] (fun n : ℕ => a * log (log n)) := by
  have hj := tendsto_log_atTop.comp (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have ha' := zero_lt_one.trans_le ha
  have hh := (rank_squeeze (J := fun n => log (log n)) (r := fun n => omegaQuantile n (t n))
    (F := fun n => f (π n+t n) n) ha' hj hlim hb).div_const a
  rw [div_self ha'.ne'] at hh
  apply isEquivalent_of_tendsto_one
  refine hh.congr fun n => ?_
  rw [Pi.div_apply,div_mul_eq_div_div,div_right_comm]

end KiwiLean.P16a
