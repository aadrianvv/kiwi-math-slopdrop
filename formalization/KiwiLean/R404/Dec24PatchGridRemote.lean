import KiwiLean.R404.Dec24PatchGridCore

/-! R404 §8, (17): a literal lattice cover by one anchored box and
O(k) remote patches, with a k-independent number of patches per
reservoir box. All roundings are integer Euclidean division. -/

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

open Set Finset
open scoped Classical

namespace KiwiLean.R404.Triangular

private theorem patchIndex_mem_all {k l : ℕ} (hl : 100 ≤ l) {x : Site}
    (hx : x ∈ reservoirShieldRectangle k l) :
    patchIndex (reservoirPatchStep l) x ∈ allReservoirPatchIndices k := by
  let t := reservoirPatchStep l
  have ht : 0 < (t:ℤ) := by exact_mod_cast reservoirPatchStep_pos hl
  have H : (l:ℤ) ≤ 200*(t:ℤ) := by exact_mod_cast (reservoirPatchStep_comparison hl).2
  obtain ⟨hlx,hux,hly,huy⟩ := hx
  have h8 : 0 ≤ 8*(k:ℤ)+6 := by positivity
  have X : x.1 ≤ (1600*(k:ℤ)+1200)*(t:ℤ) :=
    hux.trans ((mul_le_mul_of_nonneg_left H h8).trans_eq (by ring))
  have Y : x.2 ≤ 1200*(t:ℤ) := by linarith only [huy,H]
  apply Finset.mem_product.mpr
  constructor
  · apply Finset.mem_Icc.mpr
    change (-1200:ℤ) ≤ x.1/(t:ℤ) ∧ x.1/(t:ℤ) ≤ 1600*(k:ℤ)+1200
    exact ⟨(Int.le_ediv_iff_mul_le ht).mpr (by linarith only [hlx,H]),
      (Int.ediv_le_iff_le_mul ht).mpr (by linarith only [X,ht])⟩
  · apply Finset.mem_Icc.mpr
    change (-1200:ℤ) ≤ x.2/(t:ℤ) ∧ x.2/(t:ℤ) ≤ 1200
    exact ⟨(Int.le_ediv_iff_mul_le ht).mpr (by linarith only [hly,H]),
      (Int.ediv_le_iff_le_mul ht).mpr (by linarith only [Y,ht])⟩

theorem remoteReservoirPatch_cover {k l : ℕ} (hl : 100 ≤ l) {x : Site}
    (hx : x ∈ reservoirShieldRectangle k l) (hFar : x ∉ boxAround 0 (l/10)) :
    ∃ j ∈ remoteReservoirPatchIndices k l,
      x ∈ boxAround (patchCenter (reservoirPatchStep l) j) (reservoirPatchStep l) := by
  let t := reservoirPatchStep l
  let j := patchIndex t x
  have hu : x ∈ boxAround (patchCenter t j) t := mem_box_patchCenter (reservoirPatchStep_pos hl) x
  refine ⟨j,Finset.mem_filter.mpr ⟨patchIndex_mem_all hl hx,?_⟩,hu⟩
  change 3*t < latticeDist 0 (patchCenter t j)
  by_contra! h
  have H := (latticeDist_triangle 0 (patchCenter t j) x).trans
    (Nat.add_le_add h (show latticeDist (patchCenter t j) x ≤ t from hu))
  have ht : 100*t ≤ l := (reservoirPatchStep_comparison hl).1
  apply hFar
  change latticeDist 0 x ≤ l/10
  omega


end KiwiLean.R404.Triangular
