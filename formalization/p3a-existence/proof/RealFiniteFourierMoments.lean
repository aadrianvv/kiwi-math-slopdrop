import FiniteFourierMomentIndex
import MomentCoefficientBounds
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

namespace KiwiLean.P3a
open MeasureTheory AddCircle
open scoped BigOperators Classical

theorem finite_fourier_integrable_pow {ν : Type*} [Fintype ν] (f : ν→ℤ) (a : ν→ℂ) (m : ℕ) :
    Integrable (fun t : AddCircle (1:ℝ) => (finiteFourierValue f a t)^m) haarAddCircle := by
  apply Continuous.integrable_of_hasCompactSupport
  · unfold finiteFourierValue
    fun_prop
  · exact HasCompactSupport.of_compactSpace _

theorem real_fourier_even_moment_eq_coeff_sum {ν ι : Type*} [Fintype ν] [Fintype ι]
    (f : ν→ℤ) (a : ν→ℂ) (q : ℕ) (hq : Fintype.card ι=2*q)
    (s : ν≃ν) (hs : ∀ i,f (s i)=-f i) (ha : ∀ i,a (s i)=star (a i)) :
    ∫ t : AddCircle (1:ℝ), |(finiteFourierValue f a t).re|^(2*q) ∂haarAddCircle =
      ∑ x∈zeroSumWords (ι:=ι) (fun n => (f n:ℚ)),(∏ i,a (x i)).re := by
  classical
  have H := congrArg Complex.re (finite_fourier_moment_on_index (ι:=ι) f a (2*q) hq)
  have hI :
      (∫ t : AddCircle (1:ℝ), ((finiteFourierValue f a t)^(2*q)).re ∂haarAddCircle) =
      (∫ t : AddCircle (1:ℝ), (finiteFourierValue f a t)^(2*q) ∂haarAddCircle).re :=
    integral_re (finite_fourier_integrable_pow f a (2*q))
  rw [←hI] at H
  have He (t : AddCircle (1:ℝ)) :
      ((finiteFourierValue f a t)^(2*q)).re=|(finiteFourierValue f a t).re|^(2*q) := by
    let x := finiteFourierValue f a t
    have Hx : ((x.re:ℝ):ℂ)=x := finiteFourierValue_eq_real_re f a s hs ha t
    change (x^(2*q)).re=|x.re|^(2*q)
    calc
      _ = x.re^(2*q) := by conv_lhs => rw [←Hx,←Complex.ofReal_pow,Complex.ofReal_re]
      _ = _ := by rw [pow_mul,pow_mul,sq_abs]
  simp_rw [He] at H
  rw [H]
  change Complex.reCLM _ = _
  rw [map_sum,zeroSumWords,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  have hx : (∑ i,f (x i))=0 ↔ (∑ i,(f (x i):ℚ))=0 := by exact_mod_cast Iff.rfl
  by_cases h : (∑ i,f (x i))=0
  · rw [ite_eq_left h,ite_eq_left (hx.mp h)]
    rfl
  · rw [ite_eq_right h,ite_eq_right (fun k => h (hx.mpr k)),map_zero]

#print axioms real_fourier_even_moment_eq_coeff_sum
end KiwiLean.P3a
