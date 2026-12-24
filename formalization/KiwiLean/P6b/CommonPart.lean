import KiwiLean.P6b.InducedParts
import KiwiLean.P6b.Reassignment
import KiwiLean.P6b.Reinsertion

/-! Reinsertion using the partition inherited from the whole graph. -/
namespace KiwiLean.P6b
open Finset KiwiLean.P6a
open scoped Classical
noncomputable section

variable {V W I : Type} [Fintype V]

def commonPart (G : SimpleGraph V) (c : V → I) (R : Finset V) (i : I) :=
  (colorPart c i).filter (fun y ↦ ∀ u ∈ R, G.Adj u y)

@[simp] theorem mem_commonPart {G : SimpleGraph V} {c : V → I} {R : Finset V}
    {i : I} {y : V} :
    y ∈ commonPart G c R i ↔ c y = i ∧ ∀ u ∈ R, G.Adj u y := by
  simp [commonPart,colorPart]

@[simp] theorem commonPart_singleton (G : SimpleGraph V) (c : V → I) (u : V) (i : I) :
    commonPart G c {u} i = neighborsFor G c u i := by
  ext y
  simp

variable [DecidableEq V]

@[simp] theorem commonPart_pair (G : SimpleGraph V) (c : V → I) (u v : V) (i : I) :
    commonPart G c {u,v} i = pairNeighbors G c u v i := by
  ext y
  simp [pairNeighbors,and_assoc]

variable [Fintype W]

/-- Every common neighbor survives deletion of R by irreflexivity. -/
theorem backset_common_card (G : SimpleGraph V) (e : W ↪ V)
    (c : V → I) (R : Finset V) (hr : ∀ y ∉ R, y ∈ Set.range e) (i : I) :
    (backset e (commonPart G c R i)).card = (commonPart G c R i).card := by
  refine backset_card_eq e _ ?_
  intro y hy
  exact hr y (fun h ↦ ((mem_commonPart.mp hy).2 y h).ne rfl)

theorem backset_common_color (G : SimpleGraph V) (e : W ↪ V)
    (c : V → I) (R : Finset V) (i : I) :
    backset e (commonPart G c R i) ⊆ colorPart (c ∘ e) i := by
  intro w hw
  exact mem_filter.mpr ⟨mem_univ _,(mem_commonPart.mp (mem_backset.mp hw)).1⟩

/-- The good-event fiber bound can use the original graph's edit radius.
Only the surviving labels are tested by the high-count hypotheses. -/
theorem reinsert_common_bound [Nonempty W] [DecidableEq W] [Fintype I] [DecidableEq I]
    (G : SimpleGraph V) (e : W ↪ V) (c : V → I) (J : Finset I) (R : Finset V)
    (hR : G.IsClique (↑R : Set V))
    (x : V → ℝ) (v : I → ℝ) (ε : ℝ) (hx : Feasible G x) (hv : ∑ i, v i = 1)
    (Q : ℕ) (hQ : Fintype.card I * editRadius G c ≤ Q)
    (hhigh : ∀ i ∉ J, Q <
      ((backset e (commonPart G c R i)).filter (fun w ↦ v i - ε ≤ x (e w))).card) :
    (∑ u ∈ R, x u) ≤ (∑ i ∈ J, v i) + ((Fintype.card I - J.card : ℕ):ℝ)*ε := by
  refine reinsert_bound G e (c ∘ e) J (fun i ↦ backset e (commonPart G c R i))
    R hR ?_ ?_ x v ε hx hv Q ?_ hhigh
  · intro i _ w hw
    exact (mem_commonPart.mp (mem_backset.mp hw)).1
  · intro i _ w hw
    exact (mem_commonPart.mp (mem_backset.mp hw)).2
  · exact (Nat.mul_le_mul_left _ (induced_radius_le G e c)).trans hQ

#print axioms backset_common_card
#print axioms reinsert_common_bound
end
end KiwiLean.P6b
