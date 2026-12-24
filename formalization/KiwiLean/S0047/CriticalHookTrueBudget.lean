import KiwiLean.S0047.CriticalHookSkewMultiplicity
import KiwiLean.S0047.CriticalHookCauchy
import KiwiLean.S0047.CriticalHookCharacterSquares

/-! The numerical trace separation for the genuine skew-Specht multiplicity
sum at every staircase length. No involution number, LR bound, or
representation dimension is an assumed estimate in these endpoints. -/
namespace KiwiLean.S0047.CriticalHook
open OAI.Saxl Finset
noncomputable section
open scoped Classical

def skewEnumeration {m r : ℕ} (p : Level m r) : SkewTableau r (staircase m) p.val :=
  (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_coe]
    refine Eq.trans ?_ p.property.2
    apply congrArg Finset.card
    ext x
    simp [deleted])).symm

def skewWeight {m r : ℕ} (p : Level m r) (β : Nat.Partition r) : ℕ :=
  Module.finrank ℂ (Representation.IntertwiningMap (skewSpecht (skewEnumeration p)).toRepresentation
    (spechtRep (partitionTableau β)))

theorem skewWeight_le {m r : ℕ} (p : Level m r) (β : Nat.Partition r) :
    skewWeight p β ≤ spechtDim β := skew_hom_le _ _

def trueLayer (m r : ℕ) := ∑α : SelfAt m r,∑β : Nat.Partition r,skewWeight α.val β
def trueBudget (m : ℕ) := ∑r : Fin m,trueLayer m r

theorem layer_le (m r : ℕ) : trueLayer m r ≤ (∑β : Nat.Partition r,spechtDim β)*Fintype.card (SelfAt m r) := by
  calc
    _ ≤ ∑_α : SelfAt m r,∑β : Nat.Partition r,spechtDim β :=
      Finset.sum_le_sum (fun α _=>Finset.sum_le_sum (fun β _=>skewWeight_le α.val β))
    _ = _ := by simp [Nat.mul_comm]

theorem skew_budget_small {m : ℕ} (hm:8≤m) (ht:m≤27) : 2*trueBudget m < m.factorial := by
  exact (Nat.mul_le_mul_left 2 (Finset.sum_le_sum (fun r _=>layer_le m (r:Fin m)))).trans_lt
    (finite_second_moment_gap hm ht (fun _=>spechtDim) (fun r _=>(actual_dimension_squares r).le))

def joinShort (m : ℕ) : (Σ r : Fin m,SelfAt m r) ≃ ShortSelf m where
  toFun x := ⟨x.2.val.val,x.2.val.property.1,x.2.property,
    by rw [x.2.val.property.2];exact x.1.isLt⟩
  invFun z := ⟨⟨(deleted m z.val).card,z.property.2.2⟩,
    ⟨⟨z.val,z.property.1,rfl⟩,z.property.2.1⟩⟩
  left_inv := by
    rintro ⟨⟨r,rr⟩,⟨⟨μ,a,b⟩,c⟩⟩
    change (deleted m μ).card = r at b
    subst r
    rfl
  right_inv _ := rfl

theorem layer_card_mass (m : ℕ) : (∑r : Fin m,Fintype.card (SelfAt m r))=Nat.card (ShortSelf m) := by
  rw [←Fintype.card_sigma,←Nat.card_eq_fintype_card]
  exact Nat.card_congr (joinShort m)

lemma dim_global {m r : ℕ} (hr : r<m) :
    (∑β : Nat.Partition r,spechtDim β) ≤ Nat.sqrt (2^(m-1)*(m-1).factorial) := by
  apply Nat.le_sqrt'.2
  have B : partitionBound r ≤ 2^r := by
    by_cases h:r=8
    · subst r; decide +kernel
    · rw [partitionBound,ite_eq_right h]
      exact Nat.pow_le_pow_right (by decide : 0<2) (by omega)
  exact (dimension_sum_sq _ (actual_dimension_squares r).le).trans (Nat.mul_le_mul
    (B.trans (Nat.pow_le_pow_right (by decide : 0<2) (by omega))) (Nat.factorial_le (by omega)))

theorem skew_budget_quartic {m : ℕ} (hm:1≤m) :
    (trueBudget m)^4 ≤ 2^(7*m)*((m-1).factorial)^2 := by
  let h:=Nat.sqrt (2^(m-1)*(m-1).factorial)
  apply quartic_trace_reduction (h:=h) hm _ (Nat.sqrt_le' _)
  calc
    _ ≤ ∑ r : Fin m,h*Fintype.card (SelfAt m r) := by
      exact Finset.sum_le_sum (fun r _=>(layer_le m r).trans (Nat.mul_le_mul_right _ (dim_global r.isLt)))
    _ = _ := by rw [←Finset.mul_sum,layer_card_mass,Nat.mul_comm]

/-- It now suffices to establish the representation-theoretic trace
restriction for the actual skew Hom spaces together with the ordinary hook
lower bound. No numerical trace/dimension premise remains. -/
theorem critical_from_skew_restriction {m s a : ℕ} (hm : 8≤m)
    (ord : m.factorial≤2*(s+a)) (restriction : (s-a)+(a-s)≤trueBudget m) :
    0<s ∧ 0<a := by
  have less : (s-a)+(a-s)<s+a := by
    by_cases hs:m≤27
    · have X:=skew_budget_small hm hs
      omega
    · have big : 28≤m := by omega
      have X:=skew_budget_quartic (show 1≤m by omega)
      have Y:=large_margin m big
      have Q : 16*(trueBudget m)^4 < m.factorial^4 := by
        calc
          _ ≤ 16*(2^(7*m)*((m-1).factorial)^2) := Nat.mul_le_mul_left _ X
          _ = 2^(7*m+4)*((m-1).factorial)^2 := by rw [pow_add];ring
          _ < _ := Y
      by_contra! contra
      have L:=Nat.pow_le_pow_left (ord.trans (Nat.mul_le_mul_left 2 (contra.trans restriction))) 4
      rw [mul_pow] at L
      norm_num at L
      omega
  omega

#print axioms skew_budget_small
#print axioms skew_budget_quartic
#print axioms critical_from_skew_restriction
end
end KiwiLean.S0047.CriticalHook
