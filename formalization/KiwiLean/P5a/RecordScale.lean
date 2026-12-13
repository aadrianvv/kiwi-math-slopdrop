import KiwiLean.P5a.RecordAverage
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The two time scales in finite replay: K=4h suffices for all
endpoints, whereas each selected level has quota b much larger than h. -/
namespace KiwiLean.P5a.Replay
open Real Filter
open scoped Topology
noncomputable section

def mass (h : ℕ) := (log ((2:ℝ)^h)) ^ (3/2:ℝ)

theorem mass_large (D : ℝ) :
    ∀ᶠ h : ℕ in atTop, D*(h:ℝ) ≤ mass h := by
  have ht := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)
  have he := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).comp
    (Real.tendsto_log_atTop.comp ht)
  have hp := Real.log_pos (by norm_num : (1:ℝ) < 2)
  filter_upwards [he.eventually_ge_atTop (D / log 2)] with h hh
  change D / log 2 ≤ (log ((2:ℝ)^h)) ^ (1/2:ℝ) at hh
  have hh' := mul_le_mul_of_nonneg_right ((div_le_iff₀ hp).mp hh) (Nat.cast_nonneg (α := ℝ) h)
  have hn : 0 ≤ log ((2:ℝ)^h) := log_nonneg (one_le_pow₀ (by norm_num))
  unfold mass
  rw [show (3:ℝ)/2 = 1/2+1 by norm_num,rpow_add' hn (by norm_num),rpow_one,log_pow]
  rw [log_pow] at hh'
  linarith only [hh']

theorem quota_floor {B q : ℕ} (hq : 0 < q) (hB : 2*q ≤ B) :
    0 < B/q ∧ B ≤ 2*q*(B/q) := by
  have hb : 0 < B/q := (Nat.le_div_iff_mul_le hq).mpr (by omega)
  have hc := Nat.div_add_mod B q
  have hm := Nat.mod_lt B hq
  have ht := Nat.mul_le_mul_left q (show 1 ≤ B/q from hb)
  rw [Nat.mul_one] at ht
  refine ⟨hb,?_⟩
  rw [mul_assoc]
  omega

theorem quota_large {q : ℕ} (hq : 0 < q) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ h : ℕ in atTop, ∀ B : ℕ, 2 * mass h ≤ B →
      0 < B/q ∧ B ≤ 2*q*(B/q) ∧ (400:ℝ)*h ≤ δ*((B/q:ℕ):ℝ) := by
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  filter_upwards [mass_large q, mass_large (400*(q:ℝ)/δ), eventually_ge_atTop (1:ℕ)] with h hc hd' hh
  intro B hB
  have hh' : (1:ℝ) ≤ h := by exact_mod_cast hh
  have hB' : 2*q ≤ B := by
    have hc' := le_mul_of_one_le_right hq'.le hh'
    exact_mod_cast (show (2:ℝ)*q ≤ B by linarith)
  obtain ⟨hb,hf⟩ := quota_floor hq hB'
  refine ⟨hb,hf,?_⟩
  have hf' : (B:ℝ) ≤ 2*(q:ℝ)*((B/q:ℕ):ℝ) := by exact_mod_cast hf
  have hh'' := (div_le_iff₀ hd).mp (show (400*(q:ℝ)*h) / δ ≤ mass h by
    rw [mul_div_right_comm (400*(q:ℝ))]; exact hd')
  apply le_of_mul_le_mul_left _ hq'
  linarith only [hh'',mul_le_mul_of_nonneg_right hB hd.le,mul_le_mul_of_nonneg_right hf' hd.le]

theorem loss_small {δ : ℝ} {h b : ℕ} (hd : 0 < δ) (hh : 1 ≤ h) (hb : 0 < b)
    (hl : (400:ℝ)*h ≤ δ*b) : loss b (4*h) (log (64/δ)) ≤ δ := by
  have he : exp (-log (64/δ)) = δ/64 := by
    rw [exp_neg,exp_log (by positivity),inv_div]
  unfold loss
  rw [he,Nat.cast_mul,Nat.cast_ofNat]
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have hh' : (1:ℝ) ≤ h := by exact_mod_cast hh
  field_simp
  linarith

theorem rare_levels {q m : ℕ} (hq : 0 < q) (hm : 2*q ≤ m) :
    (5:ℝ)^m * ((1/10:ℝ)^(2*q))^(m/q) ≤ (1/2:ℝ)^m := by
  obtain ⟨_,h⟩ := quota_floor hq hm
  rw [← pow_mul]
  have he := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/10) (by norm_num) h
  refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (5:ℝ)^m)).trans_eq ?_
  rw [← mul_pow]; norm_num

theorem rare_global (L h : ℕ) :
    (↑(L*(2^h)^2:ℕ):ℝ) * (2*exp (-(↑(4*h:ℕ):ℝ))) ≤
      2*(L:ℝ)*(1/2:ℝ)^h := by
  have he : exp (-4) ≤ 1/8 := by
    rw [exp_neg,← one_div]
    refine one_div_le_one_div_of_le (by norm_num) ?_
    have ht := add_one_le_exp (2:ℝ)
    rw [show (4:ℝ) = 2+2 by norm_num,exp_add]
    nlinarith
  have hh := pow_le_pow_left₀ (exp_pos _).le he h
  have eh : exp (-(↑(4*h:ℕ):ℝ)) = exp (-4)^h := by
    rw [← exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [eh,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat]
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh
    (by norm_num : (0:ℝ) ≤ 2)) (by positivity)) ?_
  rw [← pow_mul,Nat.mul_comm h, pow_mul]
  have hpow : ((2:ℝ)^2)^h*(1/8)^h = (1/2)^h := by rw [← mul_pow]; norm_num
  linarith only [congrArg (fun z : ℝ ↦ (L:ℝ)*z) hpow]

theorem rare_both (L : ℕ) {q : ℕ} (hq : 0 < q) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ h : ℕ in atTop,
      (↑(L*(2^h)^2:ℕ):ℝ) * (2*exp (-(↑(4*h:ℕ):ℝ))) +
      (5:ℝ)^(2^h:ℕ) * ((1/10:ℝ)^(2*q))^((2^h:ℕ)/q) ≤ c := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have hw := tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2)
  have hu := (ht.const_mul (2*(L:ℝ))).add (ht.comp hw)
  rw [mul_zero,add_zero] at hu
  filter_upwards [hu.eventually (gt_mem_nhds hc),hw.eventually_ge_atTop (2*q)] with h hh h'
  exact (add_le_add (rare_global L h) (rare_levels hq h')).trans (le_of_lt hh)

#print axioms quota_large
#print axioms rare_both
end
end KiwiLean.P5a.Replay
