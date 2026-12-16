import KiwiLean.R399.HigherTypes
import KiwiLean.R399.AttachmentStep

/-! R399 §6: equality of higher types really controls attachment after
any flip constant on the parent labels, with the self-pair excluded.
This is checked for the concrete type recursion, not a supplied bit
consistency theorem. -/

open Finset
open scoped Classical

namespace KiwiLean.R399

variable {V : Type*} [Fintype V]

noncomputable def predictedNeighbors (row : V → V → Prop)
    (pred : V → V → Bool) (x : V) : Finset V :=
  Finset.univ.filter fun y => y ≠ x ∧ decide (row x y) ≠ pred x y

theorem higherType_attachment (row : V → V → Prop) (A : Finset V) (j : ℕ)
    (pred : V → V → Bool)
    (block : ∀ u v x y, higherType row A j u = higherType row A j v →
      higherType row A j x = higherType row A j y → pred u x = pred v y)
    {u v : V} (same : higherType row A (j+1) u = higherType row A (j+1) v)
    {p : TypeLabel V j}
    (hit : ∃ w ∈ predictedNeighbors row pred u, higherType row A j w = p) :
    ∃ w ∈ predictedNeighbors row pred v, higherType row A j w = p := by
  classical
  let P := higherType row A j
  have parents : P u = P v := higherType_pred same
  obtain ⟨w,hw,hwp⟩ := hit
  obtain ⟨-,hwu,hm⟩ := mem_filter.mp hw
  have sameBits := congrFun (congrArg Prod.snd same) p
  have complete : (∀ x, P x = p → x ≠ u → row u x) ↔
      (∀ x, P x = p → x ≠ v → row v x) := by
    simpa only [higherType,completeTo,decide_eq_decide,P] using congrArg Prod.fst sameBits
  have anti : (∀ x, P x = p → x ≠ u → ¬ row u x) ↔
      (∀ x, P x = p → x ≠ v → ¬ row v x) := by
    simpa only [higherType,anticompleteTo,decide_eq_decide,P] using congrArg Prod.snd sameBits
  cases hpred : pred u w with
  | false =>
    have hrow : row u w := by simpa [hpred] using hm
    have naf : ¬ (∀ x, P x = p → x ≠ v → ¬ row v x) :=
      fun safe => (anti.mpr safe w hwp hwu) hrow
    push Not at naf
    obtain ⟨z,hzp,hzv,hzr⟩ := naf
    refine ⟨z,mem_filter.mpr ⟨mem_univ _,hzv,?_⟩,hzp⟩
    rw [← block u v w z parents (hwp.trans hzp.symm),hpred]
    simp [hzr]
  | true =>
    have hrow : ¬ row u w := by simpa [hpred] using hm
    have ncf : ¬ (∀ x, P x = p → x ≠ v → row v x) :=
      fun safe => hrow (complete.mpr safe w hwp hwu)
    push Not at ncf
    obtain ⟨z,hzp,hzv,hzr⟩ := ncf
    refine ⟨z,mem_filter.mpr ⟨mem_univ _,hzv,?_⟩,hzp⟩
    rw [← block u v w z parents (hwp.trans hzp.symm),hpred]
    simp [hzr]

#print axioms higherType_attachment

end KiwiLean.R399
