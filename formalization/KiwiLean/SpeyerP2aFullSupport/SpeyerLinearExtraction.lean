module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerConstant

@[expose] public section

namespace KiwiLean.Speyer.Structure
open Polynomial
open scoped BigOperators Polynomial Classical

noncomputable def orderLinearWeight {n : ℕ} (M : Matroid (Fin (n+2))) (a : Fin (n+2) → ℝ)
    (s : FinOrder (n+2)) : ℝ :=
  (∏ k∈orderQ M s, a (s k)) *
    (∏ k∈orderA M s, (1+C (-a (s k))*X)).coeff ((orderA M s).card-1) / orderD a s

theorem orderLinear_scaled {n : ℕ} (M : Matroid (Fin (n+2))) (a : Fin (n+2) → ℝ)
    (ha : Function.Injective a) (h : ℝ) (hh : h ≠ 0) (s : FinOrder (n+2))
    (hA : 1≤(orderA M s).card) :
    (hOrderPoly M (fun i => 1-h*a i) s).coeff 1 =
      orderLinearWeight M a s * ∏ k∈orderW M s, (1-h*a (s k)) := by
  rw [lin_order_poly,coeff_C_mul,Vieta_real_scaled_coeff _ (fun k => -a (s k)) _ hA]
  unfold orderLinearWeight
  have hp : (orderQ M s).card + ((orderA M s).card-1) = n+1 := by
    have := orderAQ_card M s
    omega
  have hD := orderD_ne_zero a ha s
  field_simp
  rw [←hp,pow_add]
  ring

theorem classicalHPoly_coeff_one {n : ℕ} (M : Matroid (Fin (n+2))) (hM : M.E = Set.univ)
    (hN : ∀ i, M.IsNonloop i) (hC : ∀ i, ¬M.IsColoop i) (hr : 1≤M.eRank.toNat)
    (T : Fin (n+2) → ℝˣ) (hT : Function.Injective T) (a : Fin (n+2) → ℝ)
    (ha : Function.Injective a) :
    (classicalHPoly M (fun i => (T i : ℝ))).coeff 1 = ∑ s, orderLinearWeight M a s := by
  let P : ℝ[X] := ∑ s, C (orderLinearWeight M a s) *
    ∏ k∈orderW M s, (1+C (-a (s k))*X)
  have E : C ((classicalHPoly M (fun i => (T i : ℝ))).coeff 1) = P := by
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
    change (C ((classicalHPoly M (fun i => (T i : ℝ))).coeff 1)).eval h = P.eval h
    rw [eval_C,classicalHPoly_independent M hM hN hC T U hT hU]
    change (classicalHPoly M (fun i => 1-h*a i)).coeff 1 = P.eval h
    simp only [classicalHPoly,finsetSum_coeff,P,eval_finsetSum,eval_mul,eval_C,eval_prod,eval_add,
      eval_X,eval_one]
    apply Finset.sum_congr rfl
    intro s _
    have hA : 1≤(orderA M s).card := by rwa [orderA_card M hM s]
    simpa [sub_eq_add_neg,neg_mul,mul_comm h] using orderLinear_scaled M a ha h hh.1 s hA
  have H := congrArg (Polynomial.eval (0:ℝ)) E
  simpa [P,eval_finsetSum,eval_prod] using H

#print axioms classicalHPoly_coeff_one
end KiwiLean.Speyer.Structure
