import KiwiLean.R007.DurfeeDominance
/-! For two unequal Durfee sides the COMMON extent suffices. Apply the
one-sided criterion in the dual order if the smaller square lies in
the other diagram. Thus there are no nonlinear continuation tests
on the smaller wing; all extra coordinates of the longer side enter
the rank-k inequalities only through k times their total multiplicity. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007
open YoungDiagram Finset

theorem dominates_common_side {A B:YoungDiagram} (h:A.card=B.card) :
    Dominates A B ↔
      (∀k≤min (side A) (side B),rowPrefix B k≤rowPrefix A k) ∧
      (∀k≤min (side A) (side B),colPrefix A k≤colPrefix B k) := by
  rcases le_total (side A) (side B) with l|r
  · rw [min_eq_left l]
    exact dominates_at_durfee h _ le_rfl
  · rw [min_eq_right r,dominates_dual_iff h]
    have K:=@dominates_at_durfee B.transpose A.transpose (by simpa only [card_transpose] using h.symm)
      (side B) (by rw [side_transpose])
    simpa only [prefix_transpose,colPrefix_transpose,and_comm] using K

theorem pair_common_capped {d e:ℕ} (x:ArrayPair d) (y:ArrayPair e)
    (h:sizeOfArrays d x=sizeOfArrays e y):
    Dominates (DurfeeCode.mk d x).shape (DurfeeCode.mk e y).shape ↔
      (∀k≤min d e,k*e+cappedMass k y.1≤k*d+cappedMass k x.1) ∧
      (∀k≤min d e,k*d+cappedMass k x.2≤k*e+cappedMass k y.2) := by
  rw [dominates_common_side (by simpa only [code_card,DurfeeCode.area] using h :
       (DurfeeCode.mk d x).shape.card=(DurfeeCode.mk e y).shape.card),code_side,code_side]
  change ((∀k≤min d e, _ ≤ _) ∧ (∀k≤min d e, _ ≤ _)) ↔ _
  have E {j:ℕ} (z:ArrayPair j) (k:ℕ) (hk:k≤j):
      rowPrefix (DurfeeCode.mk j z).shape k=k*j+cappedMass k z.1 ∧
      colPrefix (DurfeeCode.mk j z).shape k=k*j+cappedMass k z.2 :=
    ⟨array_prefix_rows j z k hk,array_prefix_columns j z k hk⟩
  have K {k:ℕ} (hk:k≤min d e):k≤d ∧ k≤e := le_min_iff.mp hk
  constructor <;> rintro ⟨R,C⟩ <;> constructor <;> intro k hk
  · simpa only [(E x k (K hk).1).1,(E y k (K hk).2).1] using R k hk
  · simpa only [(E x k (K hk).1).2,(E y k (K hk).2).2] using C k hk
  · simpa only [(E x k (K hk).1).1,(E y k (K hk).2).1] using R k hk
  · simpa only [(E x k (K hk).1).2,(E y k (K hk).2).2] using C k hk

def firstWing {d w:ℕ} (x:Fin (d+w)→ℕ):Fin d→ℕ:=fun i=>x (Fin.castAdd w i)
def lastWing {d w:ℕ} (x:Fin (d+w)→ℕ):Fin w→ℕ:=fun i=>x (Fin.natAdd d i)
def tailCount {w:ℕ} (x:Fin w→ℕ):ℕ:=∑i,x i
def tailWeight {w:ℕ} (d:ℕ) (x:Fin w→ℕ):ℕ:=∑i,(d+i.val+1)*x i

theorem capped_common {d w k:ℕ} (x:Fin (d+w)→ℕ) (hk:k≤d):
    cappedMass k x=cappedMass k (firstWing x)+k*tailCount (lastWing x) := by
  unfold cappedMass tailCount firstWing lastWing
  rw [Fin.sum_univ_add,mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [min_eq_left (by simp only [Fin.val_natAdd];omega)]
theorem mass_common {d w:ℕ} (x:Fin (d+w)→ℕ):
    arrayMass x=arrayMass (firstWing x)+tailWeight d (lastWing x) := by
  unfold arrayMass tailWeight firstWing lastWing
  rw [Fin.sum_univ_add]
  rfl

#print axioms dominates_common_side
#print axioms pair_common_capped
#print axioms capped_common
end KiwiLean.R007
