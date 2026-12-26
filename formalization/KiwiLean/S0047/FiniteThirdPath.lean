import KiwiLean.S0047.FiniteThirdCoefficients
import KiwiLean.S0047.FiniteIndependentRows

/-! Any horizontal three-box strip admits an intermediate shape.
This makes the difference of the two Pieri counts nonnegative. -/
namespace KiwiLean.S0047.CriticalHook
open OAI.Saxl Finset YoungDiagram YoungGraph
noncomputable section
open scoped Classical

variable {n : ℕ}

theorem third_path_exists (p : Nat.Partition (n+3)) (b : Nat.Partition n)
    (H : (partitionDiagram p).InterlacedBy (partitionDiagram b)) :
    1 ≤ (thirdPaths p b).card := by
  let α := partitionDiagram p
  let β := partitionDiagram b
  rw [interlacedBy_iff,←geometric_interlace] at H
  have le : β.cells ⊆ α.cells := H.1
  have B : β.card = n := card_ofPartition b
  have C : α.card = n+3 := card_ofPartition p
  have ne : (α.cells \ β.cells).Nonempty := by
    apply Finset.card_pos.mp
    rw [card_sdiff_of_subset le]
    change 0 < α.card - β.card
    omega
  obtain ⟨x,hx,L⟩ := Finset.exists_min_image (α.cells \ β.cells) (fun u => u.1+u.2) ne
  obtain ⟨hit,miss⟩ := mem_sdiff.mp hx
  have A : ∀ y : ℕ × ℕ, y ≤ x → y ≠ x → y ∈ β := by
    intro y le' neq
    by_contra off
    have V := L y (mem_sdiff.mpr ⟨α.isLowerSet le' hit,off⟩)
    have I := le'.1
    have J := le'.2
    exact neq (Prod.ext (by omega) (by omega))
  let a : Addable β := ⟨x,miss,A⟩
  let γ := added a
  have D : γ.card = n+1 := by
    change (insert x β.cells).card = _
    rw [card_insert_of_notMem miss]
    exact congrArg (· + 1) B
  have E : β ≤ γ := fun _ h => mem_insert_of_mem h
  have G : γ ≤ α := by
    intro z hz
    rcases mem_insert.mp hz with rfl|e
    · exact hit
    exact le e
  apply Finset.card_pos.mpr
  refine ⟨γ.toPartition D,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  rw [show partitionDiagram (γ.toPartition D) = γ from ofPartition_toPartition D,
    interlacedBy_iff,←geometric_interlace]
  refine ⟨⟨G,?_⟩,E⟩
  intro u hu nu v hv nv eq
  exact H.2 u hu (fun x => nu (E x)) v hv (fun x => nv (E x)) eq

#print axioms third_path_exists
end
end KiwiLean.S0047.CriticalHook
