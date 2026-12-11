module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerQuadraticExtraction

@[expose] public section

namespace KiwiLean.Speyer.Structure
open Polynomial
open scoped BigOperators Polynomial Classical

noncomputable def orderConstWeight {n : ℕ} (M : Matroid (Fin (n+2))) (a : Fin (n+2) → ℝ)
    (s : FinOrder (n+2)) : ℝ :=
  (∏ k∈orderQ M s, a (s k)) * (∏ k∈orderA M s, -a (s k)) / orderD a s

theorem orderConstant_scaled {n : ℕ} (M : Matroid (Fin (n+2))) (a : Fin (n+2) → ℝ)
    (ha : Function.Injective a) (h : ℝ) (hh : h ≠ 0) (s : FinOrder (n+2)) :
    (hOrderPoly M (fun i => 1-h*a i) s).eval 0 =
      h * (orderConstWeight M a s * ∏ k∈orderW M s, (1-h*a (s k))) := by
  rw [lin_order_poly]
  simp only [eval_mul,eval_C,eval_prod,eval_add,eval_X,zero_add]
  rw [Finset.prod_mul_distrib,Finset.prod_const]
  unfold orderConstWeight
  have hp := orderAQ_card M s
  have hD := orderD_ne_zero a ha s
  field_simp
  have H := pow_add h (orderA M s).card (orderQ M s).card
  rw [hp] at H
  conv_lhs at H => rw [pow_succ]
  linear_combination -(∏ k∈orderQ M s, a (s k))*(∏ k∈orderA M s, -a (s k))*
    (∏ k∈orderW M s, (1-h*a (s k)))*H

theorem classicalHPoly_constant_zero {n : ℕ} (M : Matroid (Fin (n+2))) (hM : M.E = Set.univ)
    (hN : ∀ i, M.IsNonloop i) (hC : ∀ i, ¬M.IsColoop i)
    (T : Fin (n+2) → ℝˣ) (hT : Function.Injective T) :
    (classicalHPoly M (fun i => (T i : ℝ))).coeff 0 = 0 := by
  let a : Fin (n+2) → ℝ := fun i => (T i : ℝ)
  have ha : Function.Injective a := fun _ _ H => hT (Units.ext H)
  let P : ℝ[X] := X * (∑ s, C (orderConstWeight M a s) *
    ∏ k∈orderW M s, (1+C (-a (s k))*X))
  have E : C ((classicalHPoly M a).eval 0) = P := by
    apply eq_of_infinite_eval_eq
    apply (valid_character_infinite a).mono
    intro h hh
    change h ≠ 0 ∧ ∀ i, 1-h*a i ≠ 0 at hh
    let U (i : Fin (n+2)) : ℝˣ := Units.mk0 _ (hh.2 i)
    have hU : Function.Injective U := by
      intro i j H
      apply ha
      have H' := congrArg (fun (u : ℝˣ) => (u : ℝ)) H
      change 1-h*a i = 1-h*a j at H'
      exact (mul_left_cancel₀ hh.1) (by linarith)
    change (C ((classicalHPoly M a).eval 0)).eval h = P.eval h
    rw [eval_C,show classicalHPoly M a = classicalHPoly M (fun i => (U i : ℝ))
      from classicalHPoly_independent M hM hN hC T U hT hU]
    change (classicalHPoly M (fun i => 1-h*a i)).eval 0 = P.eval h
    simp only [classicalHPoly,eval_finsetSum]
    simp_rw [orderConstant_scaled M a ha h hh.1]
    simp only [P,eval_mul,eval_X,eval_finsetSum,eval_C,eval_prod,eval_add,eval_one,
      ←Finset.mul_sum]
    simp [sub_eq_add_neg,neg_mul,mul_comm h]
  have H := congrArg (Polynomial.eval (0:ℝ)) E
  simpa [P,coeff_zero_eq_eval_zero,a] using H

#print axioms classicalHPoly_constant_zero
end KiwiLean.Speyer.Structure
