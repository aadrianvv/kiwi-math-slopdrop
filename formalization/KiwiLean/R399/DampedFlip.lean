import KiwiLean.R399.DirectedTypePrediction
import KiwiLean.R399.RepresentativeMajority
import KiwiLean.R399.HigherTypeBall
import KiwiLean.R399.TransversalFlip
import Mathlib.Data.Fintype.EquivFin

/-! R399 §6: each large damped transition gives one actual symmetric
flip with a uniform radius bound. -/

open Finset
open scoped Classical

namespace KiwiLean.R399

theorem exists_damped_flip {V : Type*} [Fintype V] [DecidableEq V]
    (row : V → V → Prop) (hsym : ∀ x y, row x y = row y x)
    (A S : Finset V) (hs : S ⊆ A) (r k H : ℕ)
    (d : Damped row (higherType row A r) S k H) :
    ∃ g, BlockFlip (openType row S) g ∧
      ∀ x, ((closedReach (flipNeighbors row g) x r).image (openType row A)).card ≤
        (3*(10*k^2+4*H)+1)^r := by
  classical
  let e := Fintype.equivFin V
  let _ : LinearOrder V := LinearOrder.lift' e e.injective
  let Q := openType row S
  let P := higherType row A r
  let M := 10*k^2+4*H
  obtain ⟨old, oldBudget⟩ := exists_directed_type_prediction row
    (fun {u v} h => hsym u v ▸ h) S P d
  have refines (u v : V) (eq : P u = P v) : Q u = Q v :=
    openType_refines hs (higherType_refines_depth (Nat.zero_le r) eq)
  obtain ⟨new, symmetric, newBudget⟩ := exists_symmetric_type_prediction row hsym P Q refines old M oldBudget
  let p (x y : V) := new (Q x) (Q y)
  let g (x y : V) : Prop := p x y = true
  have flip : BlockFlip Q g := by
    refine ⟨fun x y => ?_,fun x y x' y' hx hy => ?_⟩
    · simp only [g,p,symmetric]
    · simp only [g,p,hx,hy]
  refine ⟨g,flip,?_⟩
  have sameN (x : V) : flipNeighbors row g x = predictedNeighbors row p x := by
    ext y
    rw [mem_flipNeighbors]
    simp only [predictedNeighbors,mem_filter,mem_univ,true_and,g,ne_eq]
    constructor
    · rintro ⟨hn,hb⟩
      exact ⟨Ne.symm hn,fun eq => hb (by rw [← decide_eq_true_eq (p := row x y),eq])⟩
    · rintro ⟨hn,hb⟩
      exact ⟨Ne.symm hn,fun eq => hb (decide_eq_decide.mpr (Iff.of_eq eq))⟩
  have hN : flipNeighbors row g = predictedNeighbors row p := funext sameN
  intro x
  rw [hN]
  have bd (u : V) : ((predictedNeighbors row p u).image P).card ≤ 3*M := by
    have h : (predictedNeighbors row p u).image P ⊆
        hitDiscrepancy (fun x y => decide (row x y)) P (labels P) (new (Q u) ∘ Q) u := by
      apply row_disagreement_as_flip
      · intro y hy
        simp only [predictedNeighbors,mem_filter,mem_univ,true_and] at hy
        exact hy.2
      · intro y _
        exact mem_labels.mpr ⟨y,rfl⟩
    exact (card_le_card h).trans (newBudget u)
  exact higher_type_ball_bound row A S hs r (3*M) p
    (fun u v x y hu hy => by simp only [p,Q,hu,hy]) bd x

#print axioms exists_damped_flip

end KiwiLean.R399
