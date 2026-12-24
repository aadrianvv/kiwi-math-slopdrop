import KiwiLean.R400.ThetaLambdaTransforms
import KiwiLean.R400.ThetaCusp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tight elementary small-nome bounds for the actual theta series

Use the exact square support through q³ and the exact pronic support
through q¹. The remaining coefficients are bounded by the already
checked global two-coefficient estimate. No numerical sampling or
infinite-series assertion about an unrelated theta function.
-/

namespace KiwiLean.R400.FixedThetaSmallNome

open Complex Finset
open scoped Topology BigOperators
open JacobiProduct JacobiGoldberg StripAmplitude SampleD IntervalReplay ThetaLambdaTransforms
noncomputable section

private theorem mode_norm_bound (t n : ℕ) (q : ℂ) :
    ‖modeTerm (thetaCoefficient t) q n‖ ≤ 2*‖q‖^n := by
  rw [modeTerm,norm_mul,norm_pow,Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast thetaCoefficient_le_two t n) (by positivity)

private theorem mode_summable (t : ℕ) {q : ℂ} (small : ‖q‖<1) :
    Summable (modeTerm (thetaCoefficient t) q) :=
  ((summable_geometric_of_lt_one (norm_nonneg q) small).mul_left (2:ℝ)).of_norm_bounded
    (fun n => mode_norm_bound t n q)

private theorem tail_norm_bound (t k : ℕ) {q : ℂ} (small : ‖q‖<1) :
    ‖∑' n,modeTerm (thetaCoefficient t) q (n+k)‖ ≤ 2*‖q‖^k/(1-‖q‖) := by
  have tail : HasSum (fun n : ℕ => 2*‖q‖^(n+k)) (2*‖q‖^k/(1-‖q‖)) := by
    convert (hasSum_geometric_of_lt_one (norm_nonneg q) small).mul_left (2*‖q‖^k) using 1
    · funext n
      rw [pow_add]
      ring
    · rw [div_eq_mul_inv]
  have normTail : Summable (fun n : ℕ => ‖modeTerm (thetaCoefficient t) q (n+k)‖) :=
    tail.summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => mode_norm_bound t (n+k) q)
  exact (norm_tsum_le_tsum_norm normTail).trans
    ((Summable.tsum_le_tsum (fun n => mode_norm_bound t (n+k) q) normTail tail.summable).trans_eq tail.tsum_eq)

theorem thetaThreeCore_sub_one {q : ℂ} (small : ‖q‖<1) :
    ‖powerSeries (thetaCoefficient 1) q-1‖ ≤ 2*‖q‖+2*‖q‖^4/(1-‖q‖) := by
  have a0 : thetaCoefficient 1 0=1 := by decide
  have a1 : thetaCoefficient 1 1=2 := by decide
  have a2 : thetaCoefficient 1 2=0 := by decide
  have a3 : thetaCoefficient 1 3=0 := by decide
  have head : (∑ n ∈ range 4, modeTerm (thetaCoefficient 1) q n) = 1+2*q := by
    simp [Finset.sum_range_succ,modeTerm,a0,a1,a2,a3]
  rw [powerSeries, ← (mode_summable 1 small).sum_add_tsum_nat_add 4,head]
  have e : 1+2*q+(∑' n, modeTerm (thetaCoefficient 1) q (n+4))-1 =
      2*q+(∑' n, modeTerm (thetaCoefficient 1) q (n+4)) := by ring
  rw [e]
  apply (norm_add_le _ _).trans
  rw [norm_mul, Complex.norm_ofNat]
  exact add_le_add le_rfl (tail_norm_bound 1 4 small)

theorem thetaTwoCore_sub_one {q : ℂ} (small : ‖q‖<1) :
    ‖powerSeries (thetaCoefficient 2) q-1‖ ≤ 2*‖q‖^2/(1-‖q‖) := by
  have a0 : thetaCoefficient 2 0=1 := by decide
  have a1 : thetaCoefficient 2 1=0 := by decide
  have head : (∑ n ∈ range 2, modeTerm (thetaCoefficient 2) q n) = 1 := by
    simp [Finset.sum_range_succ,modeTerm,a0,a1]
  rw [powerSeries, ← (mode_summable 2 small).sum_add_tsum_nat_add 2,head,add_sub_cancel_left]
  exact tail_norm_bound 2 2 small

private theorem theta3_deviation {τ : ℂ} (small : radius τ ≤ 7/100) :
    ‖thetaSeries 1 τ-1‖ ≤ (201/100)*radius τ := by
  have less : radius τ<1 := small.trans_lt (by norm_num)
  have h := thetaThreeCore_sub_one (q:=exactNome τ) (by simpa only [norm_nome] using less)
  rw [norm_nome] at h
  have eq : thetaSeries 1 τ=powerSeries (thetaCoefficient 1) (exactNome τ) := by
    simp [thetaSeries,thetaPrefactor]
  rw [eq]
  apply h.trans
  have nn : 0≤radius τ := Real.exp_nonneg _
  have q3 : (radius τ)^3 ≤ (7/100:ℝ)^3 := pow_le_pow_left₀ nn small _
  have raw : 2*(radius τ)^3/(1-radius τ) ≤ 1/100 := by
    apply (div_le_iff₀ (sub_pos.mpr less)).2
    linarith
  have m := mul_le_mul_of_nonneg_right raw nn
  calc
    _ = 2*radius τ + (2*(radius τ)^3/(1-radius τ))*radius τ := by ring
    _ ≤ _ := by linarith

private theorem quartic_upper {q n : ℝ} (nn : 0≤q) (small : q≤7/100)
    (nPos : 0≤n) (up : n ≤ 1+(201/100)*q) :
    n^4 ≤ 1+10*q := by
  apply (pow_le_pow_left₀ nPos up 4).trans
  have q2 : q^2≤(7/100:ℝ)^2 := pow_le_pow_left₀ nn small _
  have q3 : q^3≤(7/100:ℝ)^3 := pow_le_pow_left₀ nn small _
  have linear : 4*(201/100:ℝ)+6*(201/100:ℝ)^2*q+4*(201/100:ℝ)^3*q^2+
      (201/100:ℝ)^4*q^3 ≤ 10 := by
    linarith
  calc
    _ = 1+(4*(201/100:ℝ)+6*(201/100:ℝ)^2*q+4*(201/100:ℝ)^3*q^2+
      (201/100:ℝ)^4*q^3)*q := by ring
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right linear nn)

theorem thetaThree_fourth_bounds {τ : ℂ} (small : radius τ ≤ 7/100) :
    (17/32:ℝ) ≤ ‖thetaSeries 1 τ‖^4 ∧ ‖thetaSeries 1 τ‖^4 ≤ 1+10*radius τ := by
  have dev := theta3_deviation small
  have lower := norm_sub_norm_le (1:ℂ) (thetaSeries 1 τ)
  rw [norm_one,norm_sub_rev] at lower
  have upper := norm_sub_norm_le (thetaSeries 1 τ) (1:ℂ)
  rw [norm_one] at upper
  have lo : (8593/10000:ℝ) ≤ ‖thetaSeries 1 τ‖ := by linarith
  have hi : ‖thetaSeries 1 τ‖ ≤ 1+(201/100)*radius τ := by linarith
  exact ⟨(by norm_num : (17/32:ℝ) ≤ (8593/10000)^4).trans
    (pow_le_pow_left₀ (by norm_num) lo _),
    quartic_upper (Real.exp_nonneg _) small (norm_nonneg _) hi⟩

/-- θ₄ at τ is the same actual θ₃ series at Tτ, so the exact same
absolute envelope holds with no real-part restriction. -/
theorem thetaFour_fourth_bounds {τ : ℂ} (small : radius τ ≤ 7/100) :
    (17/32:ℝ) ≤ ‖thetaSeries 1 (T τ)‖^4 ∧ ‖thetaSeries 1 (T τ)‖^4 ≤ 1+10*radius τ := by
  have r : radius (T τ)=radius τ := by simp [T,radius,Complex.add_im]
  simpa only [r] using thetaThree_fourth_bounds (τ:=T τ) (by rw [r]; exact small)

private theorem quarter_fourth (τ : ℂ) : ‖quarterPrefactor τ‖^4=16*radius τ := by
  have value : ‖quarterPrefactor τ‖ = 2 * Real.exp (-(Real.pi / 4) * τ.im) := by
    unfold quarterPrefactor
    rw [norm_mul, Complex.norm_exp, Complex.norm_ofNat]
    congr 2
    simp [Complex.mul_re, Complex.mul_im]
  rw [value,mul_pow,← Real.exp_nat_mul,radius]
  have exponent : (4:ℝ)*(-(Real.pi/4)*τ.im) = -Real.pi*τ.im := by ring
  norm_num only [Nat.cast_ofNat]
  rw [exponent]

theorem thetaTwo_fourth_upper {τ : ℂ} (small : radius τ ≤ 7/100) :
    ‖thetaSeries 2 τ‖^4 ≤ 17*radius τ := by
  let q := exactNome τ
  have qLt : ‖q‖<1 := by
    change ‖exactNome τ‖<1
    rw [norm_nome]
    exact small.trans_lt (by norm_num)
  have r := thetaTwoCore_sub_one qLt
  have qEq : ‖q‖=radius τ := norm_nome τ
  rw [qEq] at r
  have q2 : (radius τ)^2≤(7/100:ℝ)^2 := pow_le_pow_left₀ (Real.exp_nonneg _) small _
  have rSmall : 2*(radius τ)^2/(1-radius τ) ≤ 11/1000 := by
    apply (div_le_iff₀ (sub_pos.mpr (small.trans_lt (by norm_num)))).2
    linarith
  have a := norm_sub_norm_le (powerSeries (thetaCoefficient 2) q) (1:ℂ)
  rw [norm_one] at a
  have cap : ‖powerSeries (thetaCoefficient 2) q‖ ≤ 1011/1000 := by linarith
  have identity : ‖thetaSeries 2 τ‖^4 =
      16*radius τ*‖powerSeries (thetaCoefficient 2) q‖^4 := by
    unfold thetaSeries thetaPrefactor
    rw [ite_eq_right (by decide : (2:ℕ)≠1),norm_mul,mul_pow,quarter_fourth]
  rw [identity]
  have rpos : 0≤radius τ := Real.exp_nonneg _
  calc
    _ ≤ 16*radius τ*(1011/1000:ℝ)^4 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) cap _)
        (mul_nonneg (by norm_num) rpos)
    _ = (16*(1011/1000:ℝ)^4)*radius τ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) rpos


end
end KiwiLean.R400.FixedThetaSmallNome
