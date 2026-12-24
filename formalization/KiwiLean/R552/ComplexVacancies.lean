import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! Complex log Taylor coefficients for two equally padded Bernoulli laws. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R552

def validRates (P : Multiset ℝ) : Prop := ∀ p ∈ P, 0 ≤ p ∧ p ≤ 1

def sumVacancies (P : Multiset ℝ) : ℝ := (P.map (fun p => 1-p)).sum

def powersOfRates (P : Multiset ℝ) (n : ℕ) : ℝ := (P.map (fun p => p^n)).sum

def centeredRateLog (P : Multiset ℝ) (z : ℂ) : ℂ :=
  (P.map (fun p : ℝ => Complex.log (1+(p:ℂ)*z))).sum

def rateProduct (P : Multiset ℝ) (z : ℂ) : ℂ :=
  (P.map (fun p : ℝ => 1+(p:ℂ)*z)).prod

def rateLogCoeff (P : Multiset ℝ) (n : ℕ) : ℝ :=
  (-1)^(n+1)*powersOfRates P n / n

def vacancyLogCoeff (P Q : Multiset ℝ) (n : ℕ) : ℝ := rateLogCoeff Q n - rateLogCoeff P n

lemma pow_vacancy_le {p : ℝ} (h₀ : 0 ≤ p) (h₁ : p ≤ 1) (n : ℕ) :
    0 ≤ 1-p^n ∧ 1-p^n ≤ (n:ℝ)*(1-p) := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine ⟨sub_nonneg.mpr (pow_le_one₀ h₀ h₁),?_⟩
    rw [pow_succ,Nat.cast_succ]
    have H := mul_le_mul_of_nonneg_right (pow_le_one₀ (n := n) h₀ h₁) (sub_nonneg.mpr h₁)
    nlinarith [ih.2,H]

lemma multiset_vacancy_power (P : Multiset ℝ) (h : validRates P) (n : ℕ) :
    0 ≤ (P.card:ℝ)-powersOfRates P n ∧
      (P.card:ℝ)-powersOfRates P n ≤ (n:ℝ)*sumVacancies P := by
  induction P using Multiset.induction_on with
  | empty => simp [powersOfRates,sumVacancies]
  | cons p P ih =>
    have hp := h p (Multiset.mem_cons_self _ _)
    have hP : validRates P := fun q hq => h q (Multiset.mem_cons_of_mem hq)
    have H := ih hP
    have H' := pow_vacancy_le hp.1 hp.2 n
    simp only [powersOfRates, sumVacancies, Multiset.map_cons, Multiset.sum_cons,
      Multiset.card_cons,Nat.cast_add,Nat.cast_one] at *
    constructor <;> nlinarith [H.1,H.2,H'.1,H'.2]

lemma vacancyLogCoeff_zero (P Q : Multiset ℝ) : vacancyLogCoeff P Q 0 = 0 := by
  simp [vacancyLogCoeff,rateLogCoeff]

theorem vacancyLogCoeff_bound {P Q : Multiset ℝ} (hP : validRates P)
    (hQ : validRates Q) (hc : P.card = Q.card) (n : ℕ) :
    |vacancyLogCoeff P Q n| ≤ sumVacancies P+sumVacancies Q := by
  have hp := multiset_vacancy_power P hP n
  have hq := multiset_vacancy_power Q hQ n
  have hv (A : Multiset ℝ) (h : validRates A) : 0 ≤ sumVacancies A := by
    unfold sumVacancies
    exact Multiset.sum_nonneg fun x hx => by
      obtain ⟨p,hp,rfl⟩ := Multiset.mem_map.mp hx
      exact sub_nonneg.mpr (h p hp).2
  rcases n.eq_zero_or_pos with rfl | hn
  · rw [vacancyLogCoeff_zero,abs_zero]
    exact add_nonneg (hv P hP) (hv Q hQ)
  unfold vacancyLogCoeff rateLogCoeff
  rw [← sub_div,←mul_sub,abs_div,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
    show |(n:ℝ)| = (n:ℝ) from abs_of_nonneg (Nat.cast_nonneg n)]
  apply (div_le_iff₀ (show (0:ℝ) < n by exact_mod_cast hn)).mpr
  rw [abs_le]
  push_cast [hc] at hp
  constructor <;> nlinarith [hp.1,hp.2,hq.1,hq.2,hv P hP,hv Q hQ]

private lemma rate_term_summable {p : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => (((-1:ℝ)^(n+1)*p^n/n:ℝ):ℂ)*z^n)
      (Complex.log (1+(p:ℂ)*z)) := by
  have hnorm : ‖(p:ℂ)*z‖ < 1 := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hp.2).trans_lt hz
  apply (Complex.hasSum_taylorSeries_log hnorm).congr_fun
  intro n
  push_cast
  rw [mul_pow]
  ring

theorem rateLogCoeff_hasSum {P : Multiset ℝ} (hP : validRates P) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => (rateLogCoeff P n:ℂ)*z^n) (centeredRateLog P z) := by
  induction P using Multiset.induction_on with
  | empty => simp [rateLogCoeff,powersOfRates,centeredRateLog]
  | cons p P ih =>
    have hp := hP p (Multiset.mem_cons_self _ _)
    have hP' : validRates P := fun q hq => hP q (Multiset.mem_cons_of_mem hq)
    have H := (rate_term_summable hp hz).add (ih hP')
    rw [show centeredRateLog (p::ₘ P) z =
      Complex.log (1+(p:ℂ)*z)+centeredRateLog P z by simp [centeredRateLog]]
    apply H.congr_fun
    intro n
    simp only [rateLogCoeff,powersOfRates,Multiset.map_cons,Multiset.sum_cons, mul_add, add_div,
      Complex.ofReal_add,add_mul]

theorem vacancyLogCoeff_hasSum {P Q : Multiset ℝ} (hP : validRates P) (hQ : validRates Q)
    {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => (vacancyLogCoeff P Q n:ℂ)*z^n)
      (centeredRateLog Q z-centeredRateLog P z) := by
  apply ((rateLogCoeff_hasSum hQ hz).sub (rateLogCoeff_hasSum hP hz)).congr_fun
  intro n
  simp [vacancyLogCoeff,sub_mul]

lemma rateProduct_ne_zero {P : Multiset ℝ} (hP : validRates P) {z : ℂ} (hz : ‖z‖ < 1) :
    rateProduct P z ≠ 0 := by
  unfold rateProduct
  apply Multiset.prod_ne_zero
  intro hy
  obtain ⟨p,hp,H⟩ := Multiset.mem_map.mp hy
  have h := hP p hp
  have He : (p:ℂ)*z=-1 := by linear_combination H
  have Hnorm : ‖(p:ℂ)*z‖ < 1 := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) h.2).trans_lt hz
  simp [He] at Hnorm

theorem exp_centeredRateLog {P : Multiset ℝ} (hP : validRates P) {z : ℂ} (hz : ‖z‖ < 1) :
    Complex.exp (centeredRateLog P z) = rateProduct P z := by
  induction P using Multiset.induction_on with
  | empty => simp [centeredRateLog,rateProduct]
  | cons p P ih =>
    have hP' : validRates P := fun q hq => hP q (Multiset.mem_cons_of_mem hq)
    have hp := hP p (Multiset.mem_cons_self _ _)
    have H : 1+(p:ℂ)*z ≠ 0 := by
      simpa [rateProduct] using rateProduct_ne_zero
        (P := {p}) (by intro a ha; rwa [Multiset.mem_singleton.mp ha]) hz
    simp only [centeredRateLog,rateProduct,Multiset.map_cons,Multiset.sum_cons,Multiset.prod_cons]
    rw [Complex.exp_add,Complex.exp_log H]
    exact congrArg (fun w : ℂ => (1+(p:ℂ)*z)*w) (ih hP')

theorem rateProduct_relation {P Q : Multiset ℝ} (hP : validRates P) (hQ : validRates Q)
    {z : ℂ} (hz : ‖z‖ < 1) :
    Complex.exp (centeredRateLog Q z-centeredRateLog P z) * rateProduct P z = rateProduct Q z := by
  rw [Complex.exp_sub,exp_centeredRateLog hQ hz,exp_centeredRateLog hP hz]
  field_simp [rateProduct_ne_zero hP hz]

#print axioms vacancyLogCoeff_bound
#print axioms vacancyLogCoeff_hasSum
#print axioms rateProduct_relation
end KiwiLean.R552
