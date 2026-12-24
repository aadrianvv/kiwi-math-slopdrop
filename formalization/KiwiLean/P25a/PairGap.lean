import KiwiLean.P25a.GridScale
import KiwiLean.P25a.PairCoding
import KiwiLean.R418.TupleCodingGrid
import KiwiLean.R418.TupleSetComparison
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! R407 §9. A coding square with side just above n/log n gives the
factorial-scale lower bound after paying for its row and column anchors. -/

namespace KiwiLean.P25a
open Finset Filter Real KiwiLean.R418 KiwiLean.R418.StronglyMinimalAction
set_option autoImplicit false

variable {α : Type*} {G : GroupOn α}

theorem pair_grid_counts (oligo : ∀ n, Finite (TupleOrbits G α n))
    (h : ¬ NoPairCoding G Set.univ) :
    ∃ p l : ℕ, ∀ m n : ℕ, p+m*l ≤ n → ∃ d ≤ p+m*l,
      (m^2-n)^(n-d) ≤ Nat.card (TupleOrbits G α n) := by
  classical
  by_contra fail
  apply h
  intro σ τ _ _ D T inv squares
  apply fail
  refine ⟨D.card,Fintype.card σ + Fintype.card τ,?_⟩
  intro m n room
  obtain ⟨L,R,C,_,detect⟩ := squares m
  let A := univ.image (fun i : Fin m × σ => L i.1 i.2)
  let B := univ.image (fun i : Fin m × τ => R i.1 i.2)
  let E := D ∪ (A ∪ B)
  have size : E.card ≤ D.card + m*(Fintype.card σ + Fintype.card τ) := by
    apply (card_union_le ..).trans
    apply Nat.add_le_add_left
    apply (card_union_le ..).trans
    rw [mul_add]
    exact Nat.add_le_add (card_image_le.trans (by simp)) (card_image_le.trans (by simp))
  have distinct : Function.Injective C := by
    intro v w eq
    have test := (detect w.1 w.2 w).mpr rfl
    rw [←eq] at test
    exact (detect _ _ _).mp test
  have count : (univ.image C).card = m^2 := by
    rw [card_image_of_injective _ distinct]
    simp [sq]
  have := oligo n
  refine ⟨E.card,size,?_⟩
  rw [←count]
  apply anchored_cell_orbit_count G E (univ.image C) (size.trans room)
  intro g fix x hx y hy move
  obtain ⟨v,_,rfl⟩ := mem_image.mp hx
  obtain ⟨w,_,rfl⟩ := mem_image.mp hy
  have fixed : Fixes G D g := fun a ha => fix a (mem_union_left _ ha)
  have left : g.val ∘ L w.1 = L w.1 := funext fun i =>
    fix _ (mem_union_right _ (mem_union_left _ (mem_image_of_mem
      (fun j : Fin m × σ => L j.1 j.2) (mem_univ (w.1,i)))))
  have right : g.val ∘ R w.2 = R w.2 := funext fun i =>
    fix _ (mem_union_right _ (mem_union_right _ (mem_image_of_mem
      (fun j : Fin m × τ => R j.1 j.2) (mem_univ (w.2,i)))))
  have law := inv g fixed (L w.1) (R w.2) (C v)
  rw [left,right,move] at law
  exact congrArg C ((detect w.1 w.2 v).mp (law.mp ((detect w.1 w.2 w).mpr rfl)))


theorem gap_of_pair_coding [DecidableEq α] (oligo : ∀ n, Finite (TupleOrbits G α n))
    (h : ¬ NoPairCoding G Set.univ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      (c*n/(Real.log n)^2)^n ≤ (Nat.card (SetOrbits G α n):ℝ) := by
  obtain ⟨p,l,tables⟩ := pair_grid_counts oligo h
  apply grid_scale_gap (fun n => Nat.card (SetOrbits G α n)) p l
  intro m n size
  have := oligo n
  have := set_orbits_finite_of_tuple_orbits (G:=G) (α:=α) n
  obtain ⟨d,hd,le⟩ := tables m n size
  exact ⟨d,hd,le.trans (tuple_orbits_le_set_orbits_mul_factorial n)⟩

#print axioms gap_of_pair_coding
end KiwiLean.P25a
