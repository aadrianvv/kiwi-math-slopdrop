import KiwiLean.R404.TriangularPatchGridData

/-! Symbolic pieces of the literal Stauffer grid-cover calculation. -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open Set Finset
open scoped Classical
namespace KiwiLean.R404.Triangular

theorem patchIndex_mem_all {k l : ℕ} (hl : 100 ≤ l) {x : Site}
    (hx : x ∈ reservoirShieldRectangle k l) :
    patchIndex (reservoirPatchStep l) x ∈ allReservoirPatchIndices k := by
  refine (mem_all_reservoir_indices_iff k (patchIndex (reservoirPatchStep l) x)).mpr ?_
  change ((-1200:ℤ) ≤ x.1/((reservoirPatchStep l:ℕ):ℤ) ∧ x.1/((reservoirPatchStep l:ℕ):ℤ) ≤ 1600*(k:ℤ)+1200) ∧
    ((-1200:ℤ) ≤ x.2/((reservoirPatchStep l:ℕ):ℤ) ∧ x.2/((reservoirPatchStep l:ℕ):ℤ) ≤ 1200)
  let t := reservoirPatchStep l
  have ht : 0 < (t:ℤ) := by exact_mod_cast reservoirPatchStep_pos hl
  have H : (l:ℤ) ≤ 200*(t:ℤ) := by exact_mod_cast (reservoirPatchStep_comparison hl).2
  have hlx : -(6*(l:ℤ))≤x.1 := hx.1
  have hux : x.1≤(8*(k:ℤ)+6)*(l:ℤ) := hx.2.1
  have hly : -(6*(l:ℤ))≤x.2 := hx.2.2.1
  have huy : x.2≤6*(l:ℤ) := hx.2.2.2
  have h8 : 0 ≤ 8*(k:ℤ)+6 := by positivity
  have X : x.1 ≤ (1600*(k:ℤ)+1200)*(t:ℤ) :=
    hux.trans ((mul_le_mul_of_nonneg_left H h8).trans_eq (by ring))
  have Y : x.2 ≤ 1200*(t:ℤ) := by linarith only [huy,H]
  constructor
  ·
    change (-1200:ℤ) ≤ x.1/(t:ℤ) ∧ x.1/(t:ℤ) ≤ 1600*(k:ℤ)+1200
    exact ⟨(Int.le_ediv_iff_mul_le ht).mpr (by linarith only [hlx,H]),
      (Int.ediv_le_iff_le_mul ht).mpr (by linarith only [X,ht])⟩
  ·
    change (-1200:ℤ) ≤ x.2/(t:ℤ) ∧ x.2/(t:ℤ) ≤ 1200
    exact ⟨(Int.le_ediv_iff_mul_le ht).mpr (by linarith only [hly,H]),
      (Int.ediv_le_iff_le_mul ht).mpr (by linarith only [Y,ht])⟩


end KiwiLean.R404.Triangular
