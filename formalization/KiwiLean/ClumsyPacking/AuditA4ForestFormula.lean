import KiwiLean.ClumsyPacking.AuditA4FiberBudget

namespace KiwiLean.AuditA4
open scoped BigOperators
open SimpleGraph

variable {V W X : Type*} [Fintype V] [Fintype W] [Fintype X] [DecidableEq X] [AddCommGroup X]

noncomputable def directionCount (A : SimpleGraph V) (f : V → X) (rA : V → ℤ) (e : X) :=
  Nat.card {a : OrientedEdge A rA // edgeStep f a=e}

theorem syncEdgeCount_formula (A : SimpleGraph V) (B : SimpleGraph W)
    (f : V → X) (g : W → X) (rA : V → ℤ) (rB : W → ℤ) (e₁ e₂ : X)
    (hSync : ∀ ⦃a a' : V⦄ ⦃b b' : W⦄, A.Adj a a' → B.Adj b b' →
      f a'-f a=g b'-g b → rA a<rA a' → rB b<rB b')
    (hne : e₁≠e₂) (hRank : ∀ {a b}, A.Adj a b → rA a≠rA b)
    (hf : ∀ a : OrientedEdge A rA, edgeStep f a=e₁ ∨ edgeStep f a=e₂) :
    (∑ z : X,syncEdgeCount A B f g z) =
      directionCount A f rA e₁ * directionCount B g rB e₁ +
      directionCount A f rA e₂ * directionCount B g rB e₂ := by
  classical
  have E := Fintype.card_congr
    ((syncOrientedEquiv A B f g rA rB hSync).trans
      (matchingTwoValuesEquiv (f:=edgeStep f) (g:=edgeStep g) hne hf))
  rw [Fintype.card_sigma,Fintype.card_sum,Fintype.card_prod,Fintype.card_prod] at E
  unfold directionCount
  simp only [Nat.card_eq_fintype_card]
  refine Eq.trans ?_ E
  apply Finset.sum_congr rfl
  intro z _
  rw [syncEdgeCount,Nat.card_eq_fintype_card]
  have H := oriented_card_eq_edges (syncGraph A B f g z) (fun u => rA u.val.1)
    (fun h => hRank h.1)
  rw [edgeFinset_card] at H
  exact H.symm

theorem finite_forest_difference_le (A : SimpleGraph V) (B : SimpleGraph W)
    (f : V → X) (g : W → X) (rA : V → ℤ) (rB : W → ℤ) (e₁ e₂ : X)
    (hSync : ∀ ⦃a a' : V⦄ ⦃b b' : W⦄, A.Adj a a' → B.Adj b b' →
      f a'-f a=g b'-g b → rA a<rA a' → rB b<rB b')
    (hne : e₁≠e₂) (hg : Function.Injective g) (hA : A.IsAcyclic)
    (hRank : ∀ {a b}, A.Adj a b → rA a≠rA b)
    (hf : ∀ a : OrientedEdge A rA, edgeStep f a=e₁ ∨ edgeStep f a=e₂) :
    directionCount A f rA e₁ * directionCount B g rB e₁ +
      directionCount A f rA e₂ * directionCount B g rB e₂+(supportDiffs f g).card≤
        Fintype.card V*Fintype.card W := by
  rw [← syncEdgeCount_formula A B f g rA rB e₁ e₂ hSync hne hRank hf]
  exact fiber_budget A B f g hg hA

theorem finite_forest_difference_strict (A : SimpleGraph V) (B : SimpleGraph W)
    (f : V → X) (g : W → X) (rA : V → ℤ) (rB : W → ℤ) (e₁ e₂ : X)
    (hSync : ∀ ⦃a a' : V⦄ ⦃b b' : W⦄, A.Adj a a' → B.Adj b b' →
      f a'-f a=g b'-g b → rA a<rA a' → rB b<rB b')
    (hne : e₁≠e₂) (hg : Function.Injective g) (hA : A.IsAcyclic)
    (hRank : ∀ {a b}, A.Adj a b → rA a≠rA b)
    (hf : ∀ a : OrientedEdge A rA, edgeStep f a=e₁ ∨ edgeStep f a=e₂)
    (z : X) (hz : z∈supportDiffs f g) (hD : ¬(syncGraph A B f g z).Connected) :
    directionCount A f rA e₁ * directionCount B g rB e₁ +
      directionCount A f rA e₂ * directionCount B g rB e₂+(supportDiffs f g).card<
        Fintype.card V*Fintype.card W := by
  rw [← syncEdgeCount_formula A B f g rA rB e₁ e₂ hSync hne hRank hf]
  exact fiber_budget_strict A B f g hg hA z hz hD

#print axioms finite_forest_difference_le
#print axioms finite_forest_difference_strict
end KiwiLean.AuditA4
