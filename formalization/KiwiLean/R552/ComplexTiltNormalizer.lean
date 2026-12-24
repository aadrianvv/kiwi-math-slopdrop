import KiwiLean.R552.ComplexVacancies
import KiwiLean.R552.TiltComparison
import KiwiLean.R552.BernoulliFourier

/-! Exact normalization of Bernoulli products against the real tilted
matching rate polynomials. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R552
open Polynomial

private theorem ratePolynomial_eval_cons (p : ℝ) (P : Multiset ℝ) (x : ℝ) :
    (ratePolynomial (p ::ₘ P)).eval x = (1+p*x)*(ratePolynomial P).eval x := by
  simp [ratePolynomial, Multiset.map_cons, Multiset.prod_cons]

private theorem ratePolynomial_eval_pos (P : Multiset ℝ) (hP : ∀ a ∈ P, 0 ≤ a)
    {x : ℝ} (hx : 0 ≤ x) : 0 < (ratePolynomial P).eval x := by
  induction P using Multiset.induction_on with
  | empty => simp [ratePolynomial]
  | cons p P ih =>
    rw [ratePolynomial_eval_cons]
    have hp := hP p (Multiset.mem_cons_self _ _)
    exact mul_pos (by positivity) (ih (fun a ha => hP a (Multiset.mem_cons_of_mem ha)))

theorem centeredRateLog_tilt_real (P : Multiset ℝ) (hP : ∀ a ∈ P, 0 ≤ a)
    {x y : ℝ} (hx : 0 < x) (hy : -(1/2) ≤ y) :
    centeredRateLog (tiltedRates P x) (y:ℂ) =
      ((Real.log ((ratePolynomial P).eval (x*(1+y))) -
        Real.log ((ratePolynomial P).eval x):ℝ):ℂ) := by
  have hxy : 0 ≤ x*(1+y) := mul_nonneg hx.le (by linarith)
  induction P using Multiset.induction_on with
  | empty => simp [centeredRateLog, tiltedRates, ratePolynomial]
  | cons p P ih =>
    have hp := hP p (Multiset.mem_cons_self _ _)
    have hP' : ∀ a ∈ P, 0 ≤ a := fun a ha => hP a (Multiset.mem_cons_of_mem ha)
    have h₀ : 0 < 1+p*x := by positivity
    have h₁ : 0 < 1+p*(x*(1+y)) := by positivity
    have hh : 1+bernoulliParam p x*y = (1+p*(x*(1+y)))/(1+p*x) := by
      unfold bernoulliParam
      field_simp
      ring
    have hs : 0 ≤ 1+bernoulliParam p x*y := by
      rw [hh]
      positivity
    have hm : centeredRateLog (tiltedRates (p ::ₘ P) x) (y:ℂ) =
       Complex.log (1+(bernoulliParam p x:ℂ)*(y:ℂ)) +
          centeredRateLog (tiltedRates P x) (y:ℂ) := by
      simp only [centeredRateLog,tiltedRates,Multiset.map_cons,Multiset.sum_cons]
    rw [hm,ih hP',ratePolynomial_eval_cons,ratePolynomial_eval_cons]
    rw [Real.log_mul h₀.ne' (ratePolynomial_eval_pos P hP' hx.le).ne',
      Real.log_mul h₁.ne' (ratePolynomial_eval_pos P hP' hxy).ne']
    have hlog : Complex.log (1+(bernoulliParam p x:ℂ)*(y:ℂ)) =
        ((Real.log (1+p*(x*(1+y)))-Real.log (1+p*x):ℝ):ℂ) := by
      have hh' : (1+(bernoulliParam p x:ℂ)*(y:ℂ)) = ((1+bernoulliParam p x*y:ℝ):ℂ) := by
        push_cast
        rfl
      rw [hh',← Complex.ofReal_log hs,hh,Real.log_div h₁.ne' h₀.ne']
    rw [hlog]
    push_cast
    ring

theorem centeredRateLog_tilt_gap (p q : Multiset ℝ) (hp : ∀ a∈p, 0≤a)
    (hq : ∀ a∈q, 0≤a) {x y : ℝ} (hx : 0<x) (hy : -(1/2)≤y) (_hy' : y≤0) :
    centeredRateLog (tiltedRates q x) (y:ℂ) -
        centeredRateLog (tiltedRates p x) (y:ℂ) =
      ((logRateGap p q (x*(1+y))-logRateGap p q x:ℝ):ℂ) := by
  rw [centeredRateLog_tilt_real q hq hx hy,centeredRateLog_tilt_real p hp hx hy]
  simp only [logRateGap]
  push_cast
  ring

theorem bernoulliCF_eq_rateProduct (s : Multiset ℝ) (θ : ℝ) :
    bernoulliCF s θ = rateProduct s (unitPhase θ-1) := by
  induction s using Multiset.induction_on with
  | empty => simp [bernoulliCF,bernoulliPGF,rateProduct]
  | cons p P ih =>
    have hCF : bernoulliCF (p ::ₘ P) θ = ((1-p:ℝ)+(p:ℂ)*unitPhase θ)*bernoulliCF P θ := by
      unfold bernoulliCF bernoulliPGF
      simp only [Multiset.map_cons,Multiset.prod_cons,eval₂_mul,eval₂_add,eval₂_C,eval₂_X]
      rfl
    rw [hCF,ih]
    simp only [rateProduct,Multiset.map_cons,Multiset.prod_cons]
    push_cast
    ring

#print axioms centeredRateLog_tilt_gap
#print axioms bernoulliCF_eq_rateProduct
end KiwiLean.R552
