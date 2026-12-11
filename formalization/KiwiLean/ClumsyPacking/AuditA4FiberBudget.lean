import KiwiLean.ClumsyPacking.AuditA4TwoSteps

namespace KiwiLean.AuditA4
open scoped BigOperators
open SimpleGraph

variable {V W X : Type*} [Fintype V] [Fintype W] [Fintype X] [DecidableEq X] [AddCommGroup X]

noncomputable def syncEdgeCount (A : SimpleGraph V) (B : SimpleGraph W)
    (f : V → X) (g : W → X) (z : X) : ℕ := Nat.card (syncGraph A B f g z).edgeSet

omit [Fintype X] in
theorem fiber_budget_at (A : SimpleGraph V) (B : SimpleGraph W)
    (f : V → X) (g : W → X) (hg : Function.Injective g) (hA : A.IsAcyclic) (z : X) :
    syncEdgeCount A B f g z+(if z∈supportDiffs f g then 1 else 0)≤Fintype.card (FiberPair f g z) := by
  classical
  by_cases hn : Nonempty (FiberPair f g z)
  · let : Nonempty (FiberPair f g z) := hn
    rw [ite_eq_left (mem_supportDiffs.mpr hn),syncEdgeCount,Nat.card_eq_fintype_card,← edgeFinset_card]
    exact forest_edges_bound _ (syncGraph_acyclic_fst hg hA)
  · have HZ : z∉supportDiffs f g := fun H => hn (mem_supportDiffs.mp H)
    rw [ite_eq_right HZ,syncEdgeCount]
    let : IsEmpty (FiberPair f g z) := not_nonempty_iff.mp hn
    let : IsEmpty (syncGraph A B f g z).edgeSet :=
      ⟨fun u => by obtain ⟨⟨a,_⟩,_⟩ := Sym2.mk_surjective u.val; exact isEmptyElim a⟩
    simp

theorem fiber_budget (A : SimpleGraph V) (B : SimpleGraph W)
    (f : V → X) (g : W → X) (hg : Function.Injective g) (hA : A.IsAcyclic) :
    (∑ z : X,syncEdgeCount A B f g z)+(supportDiffs f g).card≤Fintype.card V*Fintype.card W := by
  calc
    _ = ∑ z : X,(syncEdgeCount A B f g z+(if z∈supportDiffs f g then 1 else 0)) := by
      rw [Finset.sum_add_distrib]
      simp
    _ ≤ ∑ z : X,Fintype.card (FiberPair f g z) := Finset.sum_le_sum (fun z _ => fiber_budget_at A B f g hg hA z)
    _ = _ := fiber_card_sum f g

theorem fiber_budget_strict (A : SimpleGraph V) (B : SimpleGraph W)
    (f : V → X) (g : W → X) (hg : Function.Injective g) (hA : A.IsAcyclic)
    (z : X) (hz : z∈supportDiffs f g) (hD : ¬(syncGraph A B f g z).Connected) :
    (∑ y : X,syncEdgeCount A B f g y)+(supportDiffs f g).card<Fintype.card V*Fintype.card W := by
  classical
  have H : syncEdgeCount A B f g z+2≤Fintype.card (FiberPair f g z) := by
    let : Nonempty (FiberPair f g z) := mem_supportDiffs.mp hz
    rw [syncEdgeCount,Nat.card_eq_fintype_card,← edgeFinset_card]
    exact disconnected_forest_strict _ (syncGraph_acyclic_fst hg hA) hD
  calc
    _ = ∑ y : X,(syncEdgeCount A B f g y+(if y∈supportDiffs f g then 1 else 0)) := by
      rw [Finset.sum_add_distrib]
      simp
    _ < ∑ y : X,Fintype.card (FiberPair f g y) := by
      apply Finset.sum_lt_sum (fun y _ => fiber_budget_at A B f g hg hA y)
      refine ⟨z,Finset.mem_univ _,?_⟩
      rw [ite_eq_left hz]
      omega
    _ = _ := fiber_card_sum f g

#print axioms fiber_budget
#print axioms fiber_budget_strict
end KiwiLean.AuditA4
