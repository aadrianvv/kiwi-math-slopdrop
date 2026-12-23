import KiwiLean.R404.TriangularPatchGridRemote

/-! Symbolic pieces of the literal Stauffer grid-cover calculation. -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open Set Finset
open scoped Classical
namespace KiwiLean.R404.Triangular

theorem reservoirBoxPatchIndices_card {k l : ℕ} (hl : 100 ≤ l) (w : Site) :
    (reservoirBoxPatchIndices k l w).card ≤ 405^2 := by
  let t := reservoirPatchStep l
  let j₀ := patchIndex t w
  have ht : 0 < t := reservoirPatchStep_pos hl
  have ht' : l ≤ 200*t := (reservoirPatchStep_comparison hl).2
  have h0 : latticeDist (patchCenter t j₀) w ≤ t := mem_box_patchCenter ht w
  have hsub : reservoirBoxPatchIndices k l w ⊆ (finite_boxAround j₀ 202).toFinset := by
    intro j hj
    have hj' : latticeDist w (patchCenter t j) ≤ l+t := ((mem_reservoir_box_indices_iff k l w j).mp hj).2
    have H := (latticeDist_triangle (patchCenter t j₀) w (patchCenter t j)).trans
      (Nat.add_le_add h0 hj')
    rw [latticeDist_patchCenter] at H
    have H' : t*latticeDist j₀ j ≤ t*202 := by omega
    exact (finite_boxAround j₀ 202).mem_toFinset.mpr (Nat.le_of_mul_le_mul_left H' ht)
  refine (Finset.card_le_card hsub).trans_eq ?_
  rw [← Set.ncard_eq_toFinset_card _ (finite_boxAround j₀ 202),ncard_boxAround]

theorem reservoirBoxPatch_cover {k l : ℕ} (hl : 100 ≤ l) {x w : Site}
    (hx : x ∈ reservoirShieldRectangle k l) (hFar : x ∉ boxAround 0 (l/10))
    (hw : x ∈ boxAround w l) :
    ∃ j ∈ reservoirBoxPatchIndices k l w,
      x ∈ boxAround (patchCenter (reservoirPatchStep l) j) (reservoirPatchStep l) := by
  obtain ⟨j,hj,hCover⟩ := remoteReservoirPatch_cover hl hx hFar
  refine ⟨j,(mem_reservoir_box_indices_iff k l w j).mpr ⟨hj,?_⟩,hCover⟩
  exact (latticeDist_triangle w x (patchCenter (reservoirPatchStep l) j)).trans
    (Nat.add_le_add hw (by rw [latticeDist_comm]; exact hCover))

theorem remotePatch_separated_zeroArm {k l L : ℕ} {j : Site}
    (hL : L ≤ reservoirPatchStep l) (hj : j ∈ remoteReservoirPatchIndices k l) :
    L+2*reservoirPatchStep l < latticeDist 0 (patchCenter (reservoirPatchStep l) j) :=
  (Nat.add_le_add_right hL _).trans_lt (by
    have H := ((mem_remote_reservoir_indices_iff k l j).mp hj).2
    omega)

#print axioms remoteReservoirPatch_cover
#print axioms reservoirBoxPatchIndices_card
#print axioms reservoirBoxPatch_cover

end KiwiLean.R404.Triangular

