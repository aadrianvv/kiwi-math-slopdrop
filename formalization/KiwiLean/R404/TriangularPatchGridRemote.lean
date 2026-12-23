import KiwiLean.R404.TriangularPatchGridLocate

/-! Symbolic pieces of the literal Stauffer grid-cover calculation. -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open Set Finset
open scoped Classical
namespace KiwiLean.R404.Triangular

theorem remoteReservoirPatch_cover {k l : ℕ} (hl : 100 ≤ l) {x : Site}
    (hx : x ∈ reservoirShieldRectangle k l) (hFar : x ∉ boxAround 0 (l/10)) :
    ∃ j ∈ remoteReservoirPatchIndices k l,
      x ∈ boxAround (patchCenter (reservoirPatchStep l) j) (reservoirPatchStep l) := by
  let t := reservoirPatchStep l
  let j := patchIndex t x
  have hu : x ∈ boxAround (patchCenter t j) t := mem_box_patchCenter (reservoirPatchStep_pos hl) x
  refine ⟨j,(mem_remote_reservoir_indices_iff k l j).mpr ⟨patchIndex_mem_all hl hx,?_⟩,hu⟩
  change 3*t < latticeDist 0 (patchCenter t j)
  by_contra! h
  have H := (latticeDist_triangle 0 (patchCenter t j) x).trans
    (Nat.add_le_add h (show latticeDist (patchCenter t j) x ≤ t from hu))
  have ht : 100*t ≤ l := (reservoirPatchStep_comparison hl).1
  apply hFar
  change latticeDist 0 x ≤ l/10
  omega

def reservoirBoxPatchIndices (k l : ℕ) (w : Site) : Finset Site :=
  (remoteReservoirPatchIndices k l).filter fun j =>
    latticeDist w (patchCenter (reservoirPatchStep l) j) ≤ l+reservoirPatchStep l

theorem mem_reservoir_box_indices_iff (k l : ℕ) (w j : Site) :
    j∈reservoirBoxPatchIndices k l w ↔ j∈remoteReservoirPatchIndices k l ∧
      latticeDist w (patchCenter (reservoirPatchStep l) j) ≤ l+reservoirPatchStep l := by
  simp only [reservoirBoxPatchIndices,Finset.mem_filter]

end KiwiLean.R404.Triangular
