import KiwiLean.AuditC3Packing
import KiwiLean.AuditC3Medium
import KiwiLean.AuditC3Low
import Mathlib.Tactic.Ring

namespace KiwiLean.AuditC3
open Finset Set MeasureTheory

def failureBeta (l n : ℕ) : List ℕ → ℚ
  | [] => mediumBeta l n
  | e :: es => failureBeta l n es - failureBeta l (n+e) es

private theorem failCont (es : List ℕ) : Continuous (failProduct es) := by
  induction es with
  | nil => exact continuous_const
  | cons a es ih =>
    change Continuous (fun x : ℝ => (1-x^a)*failProduct es x)
    exact (by fun_prop : Continuous (fun x : ℝ => 1-x^a)).mul ih

theorem failureBeta_spec (l : ℕ) (es : List ℕ) (n : ℕ) :
    (failureBeta l n es : ℝ) = powerMoment (fun x => (1-x)^l * failProduct es x) n := by
  induction es generalizing n with
  | nil => simpa [failureBeta, failProduct] using (powerMoment_beta l n).symm
  | cons e es ih =>
    rw [failureBeta, Rat.cast_sub, ih n, ih (n+e)]
    have hc := failCont es
    have hI (k : ℕ) : IntegrableOn (fun x : ℝ => ((1-x)^l*failProduct es x)*x^k) (Ioo 0 1) :=
      (show Continuous (fun x : ℝ => ((1-x)^l*failProduct es x)*x^k) by
        exact ((by fun_prop : Continuous (fun x : ℝ => (1-x)^l)).mul hc).mul (by fun_prop)
      ).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    simp only [powerMoment]
    rw [← integral_sub (hI n) (hI (n+e))]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro x _
    change (1-x)^l*failProduct es x*x^n - (1-x)^l*failProduct es x*x^(n+e) =
      (1-x)^l*((1-x^e)*failProduct es x)*x^n
    rw [pow_add]
    ring

def exactGroupFast (d l : ℕ) (es : List ℕ) : ℚ :=
  (l:ℚ)/2+1-failureBeta l 0 es +
    (if l=0 then failureBeta 0 d (es.map (·-1)) else 0)

theorem exactGroupFast_spec (d l : ℕ) (es : List ℕ) :
    exactGroupFast d l es = exactGroupValue d l es := by
  apply Rat.cast_injective (α := ℝ)
  rw [exactGroupValue_eq]
  simp only [exactGroupFast, groupValue, Rat.cast_add, Rat.cast_sub, Rat.cast_div,
    Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_one, failureBeta_spec,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  split_ifs with h
  · subst l
    simp [failureBeta_spec, powerMoment, mul_comm]
  · simp [powerMoment]

#print axioms exactGroupFast_spec

theorem beta_denom_dvd_factorial (l n : ℕ) :
    betaDenominator l n ∣ (n+l+1).factorial := by
  refine ⟨n.factorial*l.factorial, ?_⟩
  rw [betaDenominator, Nat.mul_assoc, ← Nat.mul_assoc ((n+l).choose l),
    Nat.add_choose_mul_factorial_mul_factorial, Nat.factorial_succ]

theorem cast_exactBetaInt (S l n : ℕ) (h : betaDenominator l n ∣ S) :
    ((S / betaDenominator l n : ℕ):ℚ) = (S:ℚ)*mediumBeta l n := by
  rw [Nat.cast_div h (by exact_mod_cast (betaDenominator_pos l n).ne')]
  have hh : (1:ℚ)/(betaDenominator l n:ℚ) = mediumBeta l n :=
    betaDenominator_reciprocal l n
  rw [← hh]
  ring

def failureInt (weight : ℕ → ℤ) (n : ℕ) : List ℕ → ℤ
  | [] => weight n
  | e :: es => failureInt weight n es - failureInt weight (n+e) es

theorem failureInt_spec (S l B : ℕ) (weight : ℕ → ℤ)
    (hw : ∀ i ≤ B, (weight i : ℚ) = (S:ℚ)*mediumBeta l i)
    (es : List ℕ) (n : ℕ) (hn : n+es.sum ≤ B) :
    (failureInt weight n es : ℚ) = (S:ℚ)*failureBeta l n es := by
  induction es generalizing n with
  | nil => exact hw n (by simpa using hn)
  | cons e es ih =>
    rw [failureInt, Int.cast_sub, failureBeta,
      ih n (by simp only [List.sum_cons] at hn; omega),
      ih (n+e) (by simp only [List.sum_cons] at hn; omega)]
    ring

#print axioms failureInt_spec

private theorem failProduct_nonneg_aux (es : List ℕ) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    0 ≤ failProduct es x := by
  induction es with
  | nil => simp [failProduct]
  | cons e es ih =>
    change 0 ≤ (1-x^e)*failProduct es x
    exact mul_nonneg (sub_nonneg.mpr (pow_le_one₀ hx.1.le hx.2.le)) ih

private theorem failProduct_mono_aux {es fs : List ℕ}
    (h : List.Forall₂ (· ≤ ·) es fs) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    failProduct es x ≤ failProduct fs x := by
  induction h with
  | nil => exact le_rfl
  | @cons e f es fs h₀ h₁ ih =>
    change (1-x^e)*failProduct es x ≤ (1-x^f)*failProduct fs x
    exact mul_le_mul (sub_le_sub_left (pow_le_pow_of_le_one hx.1.le hx.2.le h₀) 1)
      ih (failProduct_nonneg_aux _ hx) (sub_nonneg.mpr (pow_le_one₀ hx.1.le hx.2.le))

theorem failureBeta_mono (l n : ℕ) {es fs : List ℕ} (h : List.Forall₂ (· ≤ ·) es fs) :
    failureBeta l n es ≤ failureBeta l n fs := by
  apply (Rat.cast_le (K := ℝ)).mp
  rw [failureBeta_spec, failureBeta_spec]
  have hI (ls : List ℕ) :
      IntegrableOn (fun x : ℝ => ((1-x)^l*failProduct ls x)*x^n) (Ioo 0 1) :=
    (show Continuous (fun x : ℝ => ((1-x)^l*failProduct ls x)*x^n) by
      exact ((by fun_prop : Continuous (fun x : ℝ => (1-x)^l)).mul (failCont ls)).mul (by fun_prop)
    ).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  unfold powerMoment
  apply setIntegral_mono_on (hI es) (hI fs) measurableSet_Ioo
  intro x hx
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (failProduct_mono_aux h hx)
      (pow_nonneg (sub_nonneg.mpr hx.2.le) _)) (pow_nonneg hx.1.le _)

theorem low_group_envelope (d l : ℕ) {es lo hi : List ℕ}
    (hlo : List.Forall₂ (· ≤ ·) lo es) (hhi : List.Forall₂ (· ≤ ·) es hi) :
    exactGroupFast d l es ≤
      (l:ℚ)/2+1-failureBeta l 0 lo +
        (if l=0 then failureBeta 0 d (hi.map (·-1)) else 0) := by
  unfold exactGroupFast
  have hm := failureBeta_mono l 0 hlo
  apply add_le_add (sub_le_sub_left hm _)
  split_ifs
  · apply failureBeta_mono
    clear hlo hm
    induction hhi with
    | nil => exact List.Forall₂.nil
    | cons h0 h1 ih => exact List.Forall₂.cons (Nat.sub_le_sub_right h0 1) ih
  · exact le_rfl

#print axioms low_group_envelope
end KiwiLean.AuditC3
