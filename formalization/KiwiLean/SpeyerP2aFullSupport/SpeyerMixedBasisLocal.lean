module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerMixedDualOrder

@[expose] public section

namespace KiwiLean.Speyer.Structure.Cells
open Set Matroid Polynomial
open scoped BigOperators Classical Polynomial

@[simp] theorem revOrder_apply {n : ℕ} (s : FinOrder (n+1)) (i : Fin (n+1)) :
    revOrder s i = s i.rev := rfl

theorem rev_neg_adjacentDenom {n : ℕ} (s : FinOrder (n+1)) (z : Fin (n+1) → ℝ) :
    adjacentDenom (List.ofFn ((fun x => -z x) ∘ revOrder s)) =
      adjacentDenom (List.ofFn (z ∘ s)) := by
  rw [adjacentDenom_ofFn,adjacentDenom_ofFn]
  rw [←Equiv.prod_comp (Fin.revPerm (n:=n))]
  apply Finset.prod_congr rfl
  intro i _
  change -z (s (i.rev.succ).rev) - -z (s (i.rev.castSucc).rev) = z (s i.succ)-z (s i.castSucc)
  rw [Fin.rev_succ,Fin.rev_castSucc,Fin.rev_rev]
  ring

theorem reflected_dual_local {n : ℕ} (M : Matroid (Fin (n+2))) (hM : M.E=univ)
    (s : FinOrder (n+2)) (z : Fin (n+2) → ℝ) :
    reflect M.eRank.toNat
      (plusQuotientPoly (orderBasisFlag M✶ (revOrder s)) ((fun x => -z x) ∘ revOrder s)) =
      basisFactor (orderBasisFlag M s) (z ∘ s) := by
  have E : plusQuotientPoly (orderBasisFlag M✶ (revOrder s)) ((fun x => -z x) ∘ revOrder s) =
      ∏ i∈orderA M s, (X+C (-z (s i))) := by
    unfold plusQuotientPoly orderA
    rw [Finset.prod_filter, ←Equiv.prod_comp Fin.revPerm]
    apply Finset.prod_congr rfl
    intro i _
    change (if orderBasisFlag M✶ (revOrder s) i.rev then 1
        else X+C (-z (s i.rev.rev))) =
      if orderBasisFlag M s i = true then X+C (-z (s i)) else 1
    rw [dual_orderFlag M hM s i,Fin.rev_rev]
    cases orderBasisFlag M s i <;> simp
  rw [E,←orderA_card M hM s,reflect_prod_X_add_C]
  exact Finset.prod_filter _ _

noncomputable def localBPolyBy {n : ℕ} (M : Matroid (Fin (n+2))) (z : Fin (n+2) → ℝ) : ℝ[X] :=
  ∑ s : FixedOrder (n+2), C ((adjacentDenom (List.ofFn (z ∘ s)))⁻¹) *
    basisFactor (orderBasisFlag M s) (z ∘ s)

theorem localBPolyBy_eq_reflect {n : ℕ} (M : Matroid (Fin (n+2))) (hM : M.E=univ)
    (z : Fin (n+2) → ℝ) :
    localBPolyBy M z = reflect M.eRank.toNat (localQPolyBy M✶ id (fun i => -z i)) := by
  unfold localBPolyBy localQPolyBy
  rw [reflect_finset_sum]
  conv_rhs => rw [←Equiv.sum_comp (Equiv.mulRight (Fin.revPerm (n:=n+2)))]
  apply Finset.sum_congr rfl
  intro s _
  change _ = reflect M.eRank.toNat (C ((adjacentDenom (List.ofFn ((fun i => -z i) ∘ revOrder s)))⁻¹) *
    plusQuotientPoly (fun i => rankJump M✶ (List.ofFn (id ∘ revOrder s)) i.val) ((fun i => -z i) ∘ revOrder s))
  rw [reflect_C_mul,rev_neg_adjacentDenom]
  simp only [Function.id_comp,← orderFlag_eq_rankJump,reflected_dual_local M hM]

theorem localBPolyBy_monomial {n : ℕ} (M : Matroid (Fin (n+2))) (hM : M.E=univ)
    (z : Fin (n+2) → ℝ) (hz : Function.Injective z) :
    localBPolyBy M z =
      C (if M✶.eRank=1 ∧ (∀ i, M✶.IsNonloop i) then 1 else 0)*X^M.eRank.toNat := by
  have E := localQPolyBy_constant M✶ id Function.injective_id
    (by simp [hM]) (fun i => -z i) (fun _ _ h => hz (neg_injective h))
  rw [localBPolyBy_eq_reflect M hM,E,reflect_C]
  rfl

#print axioms localBPolyBy_monomial
end KiwiLean.Speyer.Structure.Cells
