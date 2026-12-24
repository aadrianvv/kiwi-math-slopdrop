import KiwiLean.R552.MatchingReversedFactors
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Logarithmic derivatives of the padded vacancy product

The reciprocal-square sum is nonnegative. At x≥1 it is between
its value at 1 divided by x² and its value at 1, exactly the
uniform shape inequality used in LINEAR §1B.
-/

set_option autoImplicit false

open Set Filter Polynomial
open scoped BigOperators Topology Classical
noncomputable section
namespace KiwiLean.R552

def shiftedRootProduct (ρ : Multiset ℝ) (x : ℝ) : ℝ :=
  (ρ.map (fun r => x+r)).prod

def shiftedReciprocalSum (ρ : Multiset ℝ) (x : ℝ) : ℝ :=
  (ρ.map (fun r => (x+r)⁻¹)).sum

def shiftedReciprocalSquareSum (ρ : Multiset ℝ) (x : ℝ) : ℝ :=
  (ρ.map (fun r => 1/(x+r)^2)).sum

theorem shiftedRootProduct_pos {ρ : Multiset ℝ} (hρ : ∀ r ∈ ρ, 0 ≤ r)
    {x : ℝ} (hx : 0 < x) : 0 < shiftedRootProduct ρ x := by
  induction ρ using Multiset.induction_on with
  | empty => simp [shiftedRootProduct]
  | cons a ρ ih =>
    simp only [shiftedRootProduct,Multiset.map_cons,Multiset.prod_cons]
    have ha := hρ a (Multiset.mem_cons_self _ _)
    exact mul_pos (by positivity) (ih (fun r hr => hρ r (Multiset.mem_cons_of_mem hr)))

private theorem hasDerivAt_log_shiftedRootProduct {ρ : Multiset ℝ} (hρ : ∀ r ∈ ρ, 0 ≤ r)
    {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y => Real.log (shiftedRootProduct ρ y)) (shiftedReciprocalSum ρ x) x := by
  induction ρ using Multiset.induction_on with
  | empty => simpa [shiftedRootProduct,shiftedReciprocalSum] using hasDerivAt_const x (Real.log 1)
  | cons a ρ ih =>
    have ha := hρ a (Multiset.mem_cons_self _ _)
    have hρ' (r : ℝ) (hr : r ∈ ρ) : 0 ≤ r := hρ r (Multiset.mem_cons_of_mem hr)
    have hd := ((hasDerivAt_id x).add_const a).log (show x+a ≠ 0 by positivity)
    have hf := hd.add (ih hρ')
    simp only [shiftedReciprocalSum,Multiset.map_cons,Multiset.sum_cons]
    have hf' : HasDerivAt (fun y => Real.log (y+a)+Real.log (shiftedRootProduct ρ y))
        ((x+a)⁻¹+shiftedReciprocalSum ρ x) x := by
      rw [← one_div]
      exact hf
    refine hf'.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hx] with y hy
    have hy' : 0 < y := hy
    simp only [shiftedRootProduct,Multiset.map_cons,Multiset.prod_cons]
    exact Real.log_mul (show y+a ≠ 0 by positivity) (shiftedRootProduct_pos hρ' hy').ne'

theorem hasDerivAt_log_factored {P : ℝ[X]} {c : ℝ} {ρ : Multiset ℝ}
    (hP : P = Polynomial.C c * (ρ.map (fun r => X+Polynomial.C r)).prod)
    (hc : 0 < c) (hρ : ∀ r ∈ ρ, 0 ≤ r) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y => Real.log (P.eval y)) (shiftedReciprocalSum ρ x) x := by
  have hd := (hasDerivAt_const x (Real.log c)).add (hasDerivAt_log_shiftedRootProduct hρ hx)
  have hf : HasDerivAt (fun y => Real.log c+Real.log (shiftedRootProduct ρ y))
      (shiftedReciprocalSum ρ x) x := by
    simp only [zero_add] at hd
    exact hd
  refine hf.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx] with y hy
  rw [hP,Polynomial.eval_mul,Polynomial.eval_C]
  have HE : ((ρ.map (fun r => X+Polynomial.C r)).prod).eval y = shiftedRootProduct ρ y := by
    simp only [shiftedRootProduct,Polynomial.eval_multiset_prod,Multiset.map_map,Function.comp_def,
      Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C]
  rw [HE,Real.log_mul hc.ne' (shiftedRootProduct_pos hρ hy).ne']

private theorem hasDerivAt_shiftedReciprocalSum {ρ : Multiset ℝ}
    (hρ : ∀ r ∈ ρ, 0 ≤ r) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (shiftedReciprocalSum ρ) (-shiftedReciprocalSquareSum ρ x) x := by
  induction ρ using Multiset.induction_on with
  | empty =>
    rw [show shiftedReciprocalSum (0:Multiset ℝ) = fun _ => 0 by funext y; simp [shiftedReciprocalSum]]
    simpa [shiftedReciprocalSquareSum] using hasDerivAt_const x (0:ℝ)
  | cons a ρ ih =>
    have ha := hρ a (Multiset.mem_cons_self _ _)
    have hρ' (r : ℝ) (hr : r ∈ ρ) : 0 ≤ r := hρ r (Multiset.mem_cons_of_mem hr)
    have hd := ((hasDerivAt_id x).add_const a).inv (show x+a ≠ 0 by positivity)
    have hh := hd.add (ih hρ')
    convert hh using 1
    · funext y
      simp only [shiftedReciprocalSum,Multiset.map_cons,Multiset.sum_cons,Pi.add_apply,Pi.inv_apply,id_eq]
    · simp only [shiftedReciprocalSquareSum,Multiset.map_cons,Multiset.sum_cons,neg_add,neg_div,id_eq]

theorem neg_second_deriv_log_factored {P : ℝ[X]} {c : ℝ} {ρ : Multiset ℝ}
    (hP : P = Polynomial.C c * (ρ.map (fun r => X+Polynomial.C r)).prod)
    (hc : 0 < c) (hρ : ∀ r ∈ ρ, 0 ≤ r) {x : ℝ} (hx : 0 < x) :
    -deriv (deriv (fun y => Real.log (P.eval y))) x = shiftedReciprocalSquareSum ρ x := by
  have hD := hasDerivAt_shiftedReciprocalSum hρ hx
  have he : deriv (fun y => Real.log (P.eval y)) =ᶠ[𝓝 x] shiftedReciprocalSum ρ := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact (hasDerivAt_log_factored hP hc hρ hy).deriv
  rw [(hD.congr_of_eventuallyEq he).deriv,neg_neg]

theorem shiftedReciprocalSquareSum_bounds {ρ : Multiset ℝ} (hρ : ∀ r ∈ ρ, 0 ≤ r)
    {x : ℝ} (hx : 1 ≤ x) :
    shiftedReciprocalSquareSum ρ 1 / x^2 ≤ shiftedReciprocalSquareSum ρ x ∧
      shiftedReciprocalSquareSum ρ x ≤ shiftedReciprocalSquareSum ρ 1 := by
  have hx0 : 0 < x := by linarith only [hx]
  induction ρ using Multiset.induction_on with
  | empty => simp [shiftedReciprocalSquareSum]
  | cons a ρ ih =>
    have ha := hρ a (Multiset.mem_cons_self _ _)
    have hSeq := ih (fun r hr => hρ r (Multiset.mem_cons_of_mem hr))
    have hLow : (1/(1+a)^2)/x^2 ≤ 1/(x+a)^2 := by
      rw [div_div]
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      calc
        _ ≤ (x*(1+a))^2 := by
          apply pow_le_pow_left₀ (by positivity)
          nlinarith only [mul_nonneg (sub_nonneg.mpr hx) ha]
        _ = _ := by ring
    have hUp : 1/(x+a)^2 ≤ 1/(1+a)^2 := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      exact pow_le_pow_left₀ (by positivity) (by linarith only [hx]) 2
    simpa only [shiftedReciprocalSquareSum,Multiset.map_cons,Multiset.sum_cons,add_div] using
      And.intro (add_le_add hLow hSeq.1) (add_le_add hUp hSeq.2)

theorem neg_second_deriv_log_factored_bounds {P : ℝ[X]} {c : ℝ} {ρ : Multiset ℝ}
    (hP : P = Polynomial.C c * (ρ.map (fun r => X+Polynomial.C r)).prod)
    (hc : 0 < c) (hρ : ∀ r ∈ ρ, 0 ≤ r) {x : ℝ} (hx : 1 ≤ x) :
    (-deriv (deriv (fun y => Real.log (P.eval y))) 1)/x^2 ≤
      -deriv (deriv (fun y => Real.log (P.eval y))) x ∧
    -deriv (deriv (fun y => Real.log (P.eval y))) x ≤
      -deriv (deriv (fun y => Real.log (P.eval y))) 1 := by
  rw [neg_second_deriv_log_factored hP hc hρ zero_lt_one,
    neg_second_deriv_log_factored hP hc hρ (by linarith only [hx])]
  exact shiftedReciprocalSquareSum_bounds hρ hx

#print axioms neg_second_deriv_log_factored_bounds

end KiwiLean.R552
