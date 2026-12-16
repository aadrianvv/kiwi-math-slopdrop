import KiwiLean.R398.OuterFaceIncidence
import Mathlib.Combinatorics.SimpleGraph.Matching

/-! The boundary rays at a vertex are the transitions of a six-bit
cyclic record. The no-split exterior property gives exactly two
transitions whenever there are any, by a small kernel-checked
finite calculation. -/

namespace KiwiLean.R404.Triangular

open Set Relation Filter
noncomputable section

namespace PlaneCell

def switches (bits : Fin 6 → Bool) : Finset (Fin 6) :=
  Finset.univ.filter (fun i => bits i ≠ bits (i+1))

def NoSplitExterior (bits : Fin 6 → Bool) : Prop :=
  ∀ i j s t : Fin 6, i ≤ j → bits i = true → bits j = true →
    i ≤ s ∧ s < j → ¬ (i ≤ t ∧ t < j) → s ∈ switches bits → t ∈ switches bits → False

def CyclicColorInterval (bits : Fin 6 → Bool) : Prop :=
  ∀ i j : Fin 6, i ≤ j → bits i = bits j →
    (∀ k : Fin 6, i ≤ k ∧ k < j → k ∉ switches bits) ∨
    (∀ k : Fin 6, ¬ (i ≤ k ∧ k < j) → k ∉ switches bits)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem finite_switch_geometry_aux (x₀ x₁ x₂ x₃ x₄ x₅ : Bool) :
    let b : Fin 6 → Bool := ![x₀,x₁,x₂,x₃,x₄,x₅]
    NoSplitExterior b → ((switches b).Nonempty → (switches b).card = 2) ∧ CyclicColorInterval b := by
  dsimp only
  cases x₀ <;> cases x₁ <;> cases x₂ <;> cases x₃ <;> cases x₄ <;> cases x₅
  · intro _; constructor
    · decide
    · unfold CyclicColorInterval; decide
  · intro _; constructor
    · decide
    · unfold CyclicColorInterval; decide
  · intro _; constructor
    · decide
    · unfold CyclicColorInterval; decide
  · intro _; constructor
    · decide
    · unfold CyclicColorInterval; decide
  · intro _; constructor
    · decide
    · unfold CyclicColorInterval; decide
  · intro h; exact (h 3 5 3 2 (by decide) rfl rfl (by decide) (by decide) (by decide) (by decide)).elim
  · intro _; constructor
    · decide
    · unfold CyclicColorInterval; decide
  · intro _; constructor
    · decide
    · unfold CyclicColorInterval; decide
  · intro _; constructor
    · decide
    · unfold CyclicColorInterval; decide
  · intro h; exact (h 2 5 2 1 (by decide) rfl rfl (by decide) (by decide) (by decide) (by decide)).elim
  · intro h; exact (h 2 4 2 1 (by decide) rfl rfl (by decide) (by decide) (by decide) (by decide)).elim
  · intro h; exact (h 2 4 2 1 (by decide) rfl rfl (by decide) (by decide) (by decide) (by decide)).elim
  · intro _; constructor
    · decide
    · unfold CyclicColorInterval; decide
  · intro h; exact (h 2 5 3 1 (by decide) rfl rfl (by decide) (by decide) (by decide) (by decide)).elim
  · intro _; constructor
    · decide
    · unfold CyclicColorInterval; decide
  · intro _; constructor
    · decide
    · unfold CyclicColorInterval; decide
  · intro _; constructor
    · decide
    · unfold CyclicColorInterval; decide
  · intro h; exact (h 1 5 1 0 (by decide) rfl rfl (by decide) (by decide) (by decide) (by decide)).elim
  · intro h; exact (h 1 4 1 0 (by decide) rfl rfl (by decide) (by decide) (by decide) (by decide)).elim
  · intro h; exact (h 1 4 1 0 (by decide) rfl rfl (by decide) (by decide) (by decide) (by decide)).elim
  · intro h; exact (h 1 3 1 0 (by decide) rfl rfl (by decide) (by decide) (by decide) (by decide)).elim
  · intro h; exact (h 1 3 1 0 (by decide) rfl rfl (by decide) (by decide) (by decide) (by decide)).elim
  · intro h; exact (h 1 3 1 0 (by decide) rfl rfl (by decide) (by decide) (by decide) (by decide)).elim
  · intro h; exact (h 1 3 1 0 (by decide) rfl rfl (by decide) (by decide) (by decide) (by decide)).elim
  · intro _; constructor
    · decide
    · unfold CyclicColorInterval; decide
  · intro h; exact (h 1 5 2 0 (by decide) rfl rfl (by decide) (by decide) (by decide) (by decide)).elim
  · intro h; exact (h 1 4 2 0 (by decide) rfl rfl (by decide) (by decide) (by decide) (by decide)).elim
  · intro h; exact (h 1 4 2 0 (by decide) rfl rfl (by decide) (by decide) (by decide) (by decide)).elim
  · intro _; constructor
    · decide
    · unfold CyclicColorInterval; decide
  · intro h; exact (h 1 5 3 0 (by decide) rfl rfl (by decide) (by decide) (by decide) (by decide)).elim
  · intro _; constructor
    · decide
    · unfold CyclicColorInterval; decide
  · intro _; constructor
    · decide
    · unfold CyclicColorInterval; decide
  · intro _; constructor
    · decide
    · unfold CyclicColorInterval; decide
  · intro _; constructor
    · decide
    · unfold CyclicColorInterval; decide
  · intro h; exact (h 0 4 0 4 (by decide) rfl rfl (by decide) (by decide) (by decide) (by decide)).elim
  · intro _; constructor
    · decide
    · unfold CyclicColorInterval; decide
  · intro h; exact (h 0 3 0 3 (by decide) rfl rfl (by decide) (by decide) (by decide) (by decide)).elim
  · intro h; exact (h 0 3 0 3 (by decide) rfl rfl (by decide) (by decide) (by decide) (by decide)).elim
  · intro h; exact (h 0 3 0 4 (by decide) rfl rfl (by decide) (by decide) (by decide) (by decide)).elim
  · intro _; constructor
    · decide
    · unfold CyclicColorInterval; decide
  · intro h; exact (h 0 2 0 2 (by decide) rfl rfl (by decide) (by decide) (by decide) (by decide)).elim
  · intro h; exact (h 0 2 0 2 (by decide) rfl rfl (by decide) (by decide) (by decide) (by decide)).elim
  · intro h; exact (h 0 2 0 2 (by decide) rfl rfl (by decide) (by decide) (by decide) (by decide)).elim
  · intro h; exact (h 0 2 0 2 (by decide) rfl rfl (by decide) (by decide) (by decide) (by decide)).elim
  · intro h; exact (h 0 2 0 3 (by decide) rfl rfl (by decide) (by decide) (by decide) (by decide)).elim
  · intro h; exact (h 0 2 0 3 (by decide) rfl rfl (by decide) (by decide) (by decide) (by decide)).elim
  · intro h; exact (h 0 2 0 4 (by decide) rfl rfl (by decide) (by decide) (by decide) (by decide)).elim
  · intro _; constructor
    · decide
    · unfold CyclicColorInterval; decide
  · intro _; constructor
    · decide
    · unfold CyclicColorInterval; decide
  · intro _; constructor
    · decide
    · unfold CyclicColorInterval; decide
  · intro h; exact (h 0 4 1 4 (by decide) rfl rfl (by decide) (by decide) (by decide) (by decide)).elim
  · intro _; constructor
    · decide
    · unfold CyclicColorInterval; decide
  · intro h; exact (h 0 3 1 3 (by decide) rfl rfl (by decide) (by decide) (by decide) (by decide)).elim
  · intro h; exact (h 0 3 1 3 (by decide) rfl rfl (by decide) (by decide) (by decide) (by decide)).elim
  · intro h; exact (h 0 3 1 4 (by decide) rfl rfl (by decide) (by decide) (by decide) (by decide)).elim
  · intro _; constructor
    · decide
    · unfold CyclicColorInterval; decide
  · intro _; constructor
    · decide
    · unfold CyclicColorInterval; decide
  · intro _; constructor
    · decide
    · unfold CyclicColorInterval; decide
  · intro h; exact (h 0 4 2 4 (by decide) rfl rfl (by decide) (by decide) (by decide) (by decide)).elim
  · intro _; constructor
    · decide
    · unfold CyclicColorInterval; decide
  · intro _; constructor
    · decide
    · unfold CyclicColorInterval; decide
  · intro _; constructor
    · decide
    · unfold CyclicColorInterval; decide
  · intro _; constructor
    · decide
    · unfold CyclicColorInterval; decide
  · intro _; constructor
    · decide
    · unfold CyclicColorInterval; decide

private theorem finite_switch_geometry (b : Fin 6 → Bool) : NoSplitExterior b →
    ((switches b).Nonempty → (switches b).card = 2) ∧ CyclicColorInterval b := by
  have he : b = ![b 0,b 1,b 2,b 3,b 4,b 5] := by
    funext j
    fin_cases j <;> rfl
  exact he.symm ▸ finite_switch_geometry_aux (b 0) (b 1) (b 2) (b 3) (b 4) (b 5)

def exteriorBits (U : Set Site) (z : Site) (r : ℕ) (q : Site) (i : Fin 6) : Bool :=
  @decide (exteriorCell U z r (star q i)) (Classical.propDecidable _)

theorem mem_exterior_switches {U : Set Site} {z q : Site} {r : ℕ} (i : Fin 6) :
    i ∈ switches (exteriorBits U z r q) ↔ BoundaryDart U z r q (starRay q i) := by
  classical
  simp [switches,exteriorBits,boundary_starRay_iff]

theorem exteriorBits_noSplit {U : Set Site} (conn : ConnectedAfterDeletion U) (z : Site)
    (r : ℕ) (q : Site) : NoSplitExterior (exteriorBits U z r q) := by
  classical
  intro i j s t ij hi hj hs ht h₁ h₂
  have h₁' := boundaryDart_present ((mem_exterior_switches s).mp h₁)
  have h₂' := boundaryDart_present ((mem_exterior_switches t).mp h₂)
  exact exterior_cells_no_split conn h₁'.1 ij
    (of_decide_eq_true hi) (of_decide_eq_true hj) hs ht h₁'.2.1 h₂'.2.1

theorem exterior_switches_card {U : Set Site} (conn : ConnectedAfterDeletion U) (z : Site)
    (r : ℕ) (q : Site) (h : (switches (exteriorBits U z r q)).Nonempty) :
    (switches (exteriorBits U z r q)).card = 2 :=
  (finite_switch_geometry _ (exteriorBits_noSplit conn z r q)).1 h

theorem exterior_cyclic_interval {U : Set Site} (conn : ConnectedAfterDeletion U) (z : Site)
    (r : ℕ) (q : Site) : CyclicColorInterval (exteriorBits U z r q) :=
  (finite_switch_geometry _ (exteriorBits_noSplit conn z r q)).2

def boundaryGraph (U : Set Site) (z : Site) (r : ℕ) : SimpleGraph U where
  Adj a b := BoundaryDart U z r a.val b.val
  symm := ⟨fun _ _ h => boundaryDart_symm.mp h⟩
  loopless := ⟨fun _ h => adjacent_ne (boundaryDart_present h).2.2 rfl⟩

theorem boundaryGraph_isCycles {U : Set Site} (conn : ConnectedAfterDeletion U)
    (z : Site) (r : ℕ) : (boundaryGraph U z r).IsCycles := by
  intro q hq
  let S := switches (exteriorBits U z r q.val)
  let f : S → U := fun i =>
    ⟨starRay q.val i.val, (boundaryDart_present ((mem_exterior_switches i.val).mp i.property)).2.1⟩
  have hf : Function.Injective f := by
    intro i j h
    exact Subtype.ext (starRay_injective q.val (congrArg Subtype.val h))
  have he : Set.range f = (boundaryGraph U z r).neighborSet q := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      exact (mem_exterior_switches i.val).mp i.property
    · intro h
      obtain ⟨i,hi⟩ := starRay_surjective_neighbor (boundaryDart_present h).2.2
      have hh : i ∈ S := (mem_exterior_switches i).2 (hi.symm ▸ h)
      exact ⟨⟨i,hh⟩,Subtype.ext hi⟩
  have hS : S.Nonempty := by
    obtain ⟨x,hx⟩ := hq
    obtain ⟨i,_⟩ := Set.mem_range.mp (he.symm ▸ hx)
    exact ⟨i.val,i.property⟩
  rw [← he,Set.ncard_range_of_injective hf,Nat.card_eq_fintype_card,Fintype.card_coe]
  exact exterior_switches_card conn z r q.val hS

end PlaneCell

end
end KiwiLean.R404.Triangular
