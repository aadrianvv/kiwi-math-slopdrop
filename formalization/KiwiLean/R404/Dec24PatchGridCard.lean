import KiwiLean.R404.Dec24PatchGridRemote

/-! R404 §8, (17): a literal lattice cover by one anchored box and
O(k) remote patches, with a k-independent number of patches per
reservoir box. All roundings are integer Euclidean division. -/

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

open Set Finset
open scoped Classical

namespace KiwiLean.R404.Triangular

def reservoirBoxPatchIndices (k l : ℕ) (w : Site) : Finset Site :=
  (remoteReservoirPatchIndices k l).filter fun j =>
    latticeDist w (patchCenter (reservoirPatchStep l) j) ≤ l+reservoirPatchStep l

private theorem patchDist_arithmetic {t l d : ℕ} (h : l≤200*t) (hd : t*d≤t+(l+t)) : t*d≤t*202 := by omega

theorem reservoirBoxPatchIndices_card {k l : ℕ} (hl : 100 ≤ l) (w : Site) :
    (reservoirBoxPatchIndices k l w).card ≤ 405^2 := by
  let t := reservoirPatchStep l
  let j₀ := patchIndex t w
  have ht : 0 < t := reservoirPatchStep_pos hl
  have ht' : l ≤ 200*t := (reservoirPatchStep_comparison hl).2
  have h0 : latticeDist (patchCenter t j₀) w ≤ t := mem_box_patchCenter ht w
  have hsub : reservoirBoxPatchIndices k l w ⊆ (finite_boxAround j₀ 202).toFinset := by
    intro j hj
    have hj' : latticeDist w (patchCenter t j) ≤ l+t := (Finset.mem_filter.mp hj).2
    have H := (latticeDist_triangle (patchCenter t j₀) w (patchCenter t j)).trans
      (Nat.add_le_add h0 hj')
    rw [latticeDist_patchCenter] at H
    have H' : t*latticeDist j₀ j ≤ t*202 := patchDist_arithmetic ht' H
    exact (finite_boxAround j₀ 202).mem_toFinset.mpr (Nat.le_of_mul_le_mul_left H' ht)
  refine (Finset.card_le_card hsub).trans_eq ?_
  rw [← Set.ncard_eq_toFinset_card _ (finite_boxAround j₀ 202),ncard_boxAround]


end KiwiLean.R404.Triangular
