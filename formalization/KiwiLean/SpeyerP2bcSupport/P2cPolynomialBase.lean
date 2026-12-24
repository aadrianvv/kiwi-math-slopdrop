module

public import KiwiLean.SpeyerP2bcSupport.P2bRankDual
public import KiwiLean.SpeyerP2aFull

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Structure.Penultimate KiwiLean.Speyer.Structure KiwiLean.Speyer Set Matroid Polynomial
open scoped Classical BigOperators Polynomial

theorem actualG_const_linear_nonempty {E : Type*} [Finite E] (M : Matroid E) (he : M.E.Nonempty) :
    (actualG M).coeff 0=0 ∧ 0≤(actualG M).coeff 1 := by
  induction hk : M.E.ncard using Nat.strong_induction_on generalizing M with
  | h k ih =>
    by_cases hc : cleanGround M
    · by_cases hm : CircuitConnected M
      · exact actualG_connected_linear_and_constant M hm hc he
      · have H : ¬RankIsConnected M := hm ∘ (rankConnected_iff_circuitConnected M).mp
        unfold RankIsConnected RankConnected at H
        push Not at H
        obtain ⟨A,B,h⟩ := H
        have ha : A⊆M.E := h.2.2.2.1 ▸ subset_union_left
        have hb : B⊆M.E := h.2.2.2.1 ▸ subset_union_right
        have ua : A.ncard< k := by
          rw [←hk]
          refine ncard_lt_ncard (ha.ssubset_of_ne ?_) (Set.toFinite _)
          intro eq
          obtain ⟨x,hx⟩ := h.2.1
          exact Set.disjoint_left.mp h.2.2.1 (eq.symm ▸ hb hx) hx
        have ub : B.ncard< k := by
          rw [←hk]
          refine ncard_lt_ncard (hb.ssubset_of_ne ?_) (Set.toFinite _)
          intro eq
          obtain ⟨x,hx⟩ := h.1
          exact Set.disjoint_left.mp h.2.2.1 hx (eq.symm ▸ ha hx)
        have ca := (ih A.ncard ua (M ↾ A) h.1 rfl).1
        have cb := (ih B.ncard ub (M ↾ B) h.2.1 rfl).1
        rw [actualG_rankSplit h hc]
        constructor
        · simp [mul_coeff_zero,ca]
        · rw [coeff_mul]
          norm_num [Finset.Nat.antidiagonal_succ,ca,cb]
    · simp [actualG,he.ne_empty,hc]

theorem cubic_product_arithmetic (P Q : ℝ[X]) (hP : P.coeff 0=0) (hQ : Q.coeff 0=0) :
    (P*Q).coeff 3=P.coeff 1*Q.coeff 2+P.coeff 2*Q.coeff 1 ∧
    (P*Q).coeff 4=P.coeff 1*Q.coeff 3+P.coeff 2*Q.coeff 2+P.coeff 3*Q.coeff 1 := by
  constructor <;> rw [coeff_mul] <;> norm_num [Finset.Nat.antidiagonal_succ,hP,hQ]
  all_goals ring

#print axioms actualG_const_linear_nonempty
#print axioms cubic_product_arithmetic
end KiwiLean.Speyer.Structure.Cells
