import KiwiLean.S0047.FiniteRadiusFourCorner
import KiwiLean.S0047.FiniteRadiusFourShift

/-! The enlarged staircase at radius four is optimal at degree 63. -/
namespace KiwiLean.S0047.FiniteCore.Radius
noncomputable section
open OAI.Saxl OAI.Saxl.Columns OAI.UniversalTensorSquare YoungDiagram TenWide Shape
set_option maxHeartbeats 1500000

theorem optimal_four (a : Tableau 63 (witness 4)) : OptimalSplitSource a := by
  have self : (witness 4).transpose = witness 4 := enlarged_self_transpose ..
  apply (optimal_iff_double_required (by decide) a self).mpr
  intro μ t req
  have mass : μ.card = 55+2*4 := by simpa using (Fintype.card_congr t).symm
  suffices Both (witness 4) μ from ⟨(this true).2 _ _ t,(this false).2 _ _ t⟩
  by_cases short : μ.colLen 0 ≤ 2
  · exact two mass req short
  by_cases few : μ.colLen 0 ≤ 4
  · exact four mass (by decide) (by omega) few
  by_cases wide : max 2 (μ.rowLen 1)+8 ≤ μ.rowLen 0
  · have A : μ.card = (witness 4).card := mass.trans (weight 4).symm
    exact enlarged_all_wide (m:=10) (b:=4/2) (s:=1+4%2) (by decide) (by decide)
      (by decide) μ A (by omega) (by omega)
      (Or.inl (mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (by omega : 2 < μ.colLen 0))))
  have positive : 0 < μ.rowLen 0 := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (by omega : 0 < μ.colLen 0))
  by_cases small : rowPrefix μ 4 ≤ 23
  · have fit : μ.rowLen 0 ≤ 18 := by
      simp only [rowPrefix,Finset.sum_range_succ,Finset.sum_range_zero] at small
      omega
    exact low mass (by decide) (by decide) (by omega) (by unfold ExteriorRequired at req;omega) fit small
  have A := μ.rowLen_anti 0 1 (by decide)
  have B := μ.rowLen_anti 1 2 (by decide)
  have C := μ.rowLen_anti 2 3 (by decide)
  have high : 24 ≤ rowPrefix μ 4 := by omega
  simp only [rowPrefix,Finset.sum_range_succ,Finset.sum_range_zero] at small
  by_cases extra : μ.rowLen 2+4 ≤ μ.rowLen 1
  · exact four_shift mass (by omega) (by omega) extra
  exact band rfl t (corner_four mass high (by omega) (by omega) (by omega))

theorem degree63 : Goal 63 := ⟨_,_,optimal_four (canonicalTableau _ (weight 4))⟩

#print axioms degree63
end
end KiwiLean.S0047.FiniteCore.Radius
