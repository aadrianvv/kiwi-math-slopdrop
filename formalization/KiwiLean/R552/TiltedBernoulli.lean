import KiwiLean.R552.MatchingPositiveFactors

/-! # Exact Bernoulli factors at every positive matching activity -/

set_option autoImplicit false

open Set Finset Polynomial
open scoped BigOperators Classical
noncomputable section
namespace KiwiLean.R552

def tiltedPoly (P : ℝ[X]) (x : ℝ) : ℝ[X] :=
  Polynomial.C (P.eval x)⁻¹ * P.comp (Polynomial.C x*X)

def bernoulliParam (a x : ℝ) : ℝ := a*x/(1+a*x)

theorem bernoulliParam_nonneg {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) :
    0 ≤ bernoulliParam a x := by unfold bernoulliParam; positivity

theorem bernoulliParam_lt_one {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) :
    bernoulliParam a x < 1 := by
  unfold bernoulliParam
  exact (div_lt_one (by positivity)).mpr (by linarith)

theorem bernoulliParam_pos {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    0 < bernoulliParam a x := by unfold bernoulliParam; positivity

theorem bernoulliParam_compl {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) :
    1-bernoulliParam a x = (1+a*x)⁻¹ := by
  unfold bernoulliParam
  have H : 0 < 1+a*x := by positivity
  field_simp [H.ne']
  ring

private theorem coeff_comp_scaledX (P : ℝ[X]) (x : ℝ) (j : ℕ) :
    (P.comp (Polynomial.C x*X)).coeff j = P.coeff j * x^j := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [add_comp,coeff_add,hp,hq,coeff_add,add_mul]
  | monomial n a =>
    rw [monomial_comp,mul_pow,← Polynomial.C_pow,← mul_assoc,← Polynomial.C_mul,
      coeff_C_mul,coeff_X_pow,coeff_monomial]
    by_cases h : j=n
    · subst j
      simp
    · simp [h,Ne.symm h]

theorem coeff_tiltedPoly (P : ℝ[X]) (x : ℝ) (j : ℕ) :
    (tiltedPoly P x).coeff j = P.coeff j*x^j/P.eval x := by
  simp only [tiltedPoly,coeff_C_mul,coeff_comp_scaledX]
  rw [div_eq_inv_mul]

theorem tiltedPoly_mul (P Q : ℝ[X]) (x : ℝ) :
    tiltedPoly (P*Q) x = tiltedPoly P x * tiltedPoly Q x := by
  simp only [tiltedPoly,eval_mul,mul_inv,mul_comp,Polynomial.C_mul]
  ring

private theorem tiltedPoly_linear (a x : ℝ) (ha : 0 ≤ a) (hx : 0 ≤ x) :
    tiltedPoly (1+Polynomial.C a*X) x =
      Polynomial.C (1-bernoulliParam a x)+Polynomial.C (bernoulliParam a x)*X := by
  simp only [tiltedPoly,eval_add,eval_one,eval_mul,eval_C,eval_X,add_comp,one_comp,
    mul_comp,C_comp,X_comp,mul_add,mul_one,← mul_assoc,← Polynomial.C_mul]
  congr 1
  · rw [bernoulliParam_compl ha hx]
  · have h : (1+a*x)⁻¹*a*x = bernoulliParam a x := by
      unfold bernoulliParam
      rw [div_eq_inv_mul]
      ring
    rw [h]

theorem tiltedPoly_of_positive_factors (P : ℝ[X]) (rates : Multiset ℝ)
    (hP : P = (rates.map (fun a => (1:ℝ[X])+Polynomial.C a*X)).prod)
    (ha : ∀ a ∈ rates, 0 ≤ a) {x : ℝ} (hx : 0 ≤ x) :
    tiltedPoly P x = (rates.map (fun a =>
      Polynomial.C (1-bernoulliParam a x)+Polynomial.C (bernoulliParam a x)*X)).prod := by
  rw [hP]
  clear hP P
  induction rates using Multiset.induction_on with
  | empty => simp [tiltedPoly]
  | cons a t ih =>
    simp only [Multiset.map_cons,Multiset.prod_cons,tiltedPoly_mul]
    rw [tiltedPoly_linear a x (ha a (Multiset.mem_cons_self _ _)) hx]
    congr 1
    exact ih (fun b hb => ha b (Multiset.mem_cons_of_mem hb))

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

theorem actual_matching_tilt_factors {x : ℝ} (hx : 0 < x) :
    ∃ rates : Multiset ℝ, (∀ a ∈ rates, 0 < a) ∧
      rates.card = (realMatchingPolynomial G).natDegree ∧
      realMatchingPolynomial G = (rates.map (fun a => (1:ℝ[X])+Polynomial.C a*X)).prod ∧
      tiltedPoly (realMatchingPolynomial G) x = (rates.map (fun a =>
        Polynomial.C (1-bernoulliParam a x)+Polynomial.C (bernoulliParam a x)*X)).prod := by
  obtain ⟨rates,ha,hm,hP⟩ := realMatchingPolynomial_factors G
  exact ⟨rates,ha,hm,hP,tiltedPoly_of_positive_factors _ rates hP (fun a ha' => (ha a ha').le) hx.le⟩

#print axioms actual_matching_tilt_factors

end KiwiLean.R552
