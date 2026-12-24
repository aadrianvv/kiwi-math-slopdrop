import KiwiLean.R404.Dec24PatchGridCard

/-! R404 §8, (17): a literal lattice cover by one anchored box and
O(k) remote patches, with a k-independent number of patches per
reservoir box. All roundings are integer Euclidean division. -/

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

open Set Finset
open scoped Classical

namespace KiwiLean.R404.Triangular

theorem reservoirBoxPatch_cover {k l : ℕ} (hl : 100 ≤ l) {x w : Site}
    (hx : x ∈ reservoirShieldRectangle k l) (hFar : x ∉ boxAround 0 (l/10))
    (hw : x ∈ boxAround w l) :
    ∃ j ∈ reservoirBoxPatchIndices k l w,
      x ∈ boxAround (patchCenter (reservoirPatchStep l) j) (reservoirPatchStep l) := by
  obtain ⟨j,hj,hCover⟩ := remoteReservoirPatch_cover hl hx hFar
  refine ⟨j,Finset.mem_filter.mpr ⟨hj,?_⟩,hCover⟩
  exact (latticeDist_triangle w x (patchCenter (reservoirPatchStep l) j)).trans
    (Nat.add_le_add hw (by rw [latticeDist_comm]; exact hCover))

theorem remotePatch_separated_zeroArm {k l L : ℕ} {j : Site}
    (hL : L ≤ reservoirPatchStep l) (hj : j ∈ remoteReservoirPatchIndices k l) :
    L+2*reservoirPatchStep l < latticeDist 0 (patchCenter (reservoirPatchStep l) j) :=
  (Nat.add_le_add_right hL _).trans_lt (by
    have H := (Finset.mem_filter.mp hj).2
    omega)

#print axioms remoteReservoirPatch_cover
#print axioms reservoirBoxPatchIndices_card
#print axioms reservoirBoxPatch_cover

end KiwiLean.R404.Triangular

