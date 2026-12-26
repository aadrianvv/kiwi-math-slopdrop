import KiwiLean.S0047.FiniteRadiusTips
import KiwiLean.S0047.FiniteRadiusCorner

/-! The enlarged staircase at index 10 and radii one and two
settles degrees 57 and 59 without any induction on other degrees. -/
namespace KiwiLean.S0047.FiniteCore.Radius
noncomputable section
open OAI.Saxl OAI.Saxl.Columns OAI.UniversalTensorSquare YoungDiagram TenWide Shape
set_option maxHeartbeats 1500000

attribute [local irreducible] enlarged candidate in
theorem band {n r : ℕ} (size : 55+2*r = n) {μ : YoungDiagram}
    (t : Tableau n μ) (H : Flexible μ r) : Both (witness r) μ := by
  have E : candidate 10 (r/2) (r%2) = witness r := by
    rw [candidate_eq_enlarged _ _ _ (by decide),witness]
    congr 1
    omega
  have A : (candidate 10 (r/2) (r%2)).card = n := by rw [E,weight,size]
  rw [←E]
  exact SixtyOne.band_raw (r:=r) (canonicalTableau _ A) t H

theorem lower_radius {r k : ℕ} {μ : YoungDiagram} (le : r ≤ k)
    (H : Flexible μ k) : Flexible μ r := by
  obtain ⟨d,q,x,y,l,dp,du,qu,room,eq,cross,bound⟩ := H
  exact ⟨d,q,x,y,l,dp,du,qu,room,eq,cross,le.trans bound⟩

theorem narrow {n r : ℕ} (size : 55+2*r = n) (rp : 1 ≤ r) (ru : r ≤ 2)
    {μ : YoungDiagram} (t : Tableau n μ) (req : ExteriorRequired μ)
    (height : 5 ≤ μ.colLen 0) (thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+2*r) :
    Both (witness r) μ := by
  have mass : μ.card = 55+2*r := (show μ.card = n by simpa using (Fintype.card_congr t).symm).trans size.symm
  have positive : 0 < μ.rowLen 0 := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (by omega : 0 < μ.colLen 0))
  by_cases small : rowPrefix μ 4 ≤ 23
  · have fit : μ.rowLen 0 ≤ 18 := by
      simp only [rowPrefix,Finset.sum_range_succ,Finset.sum_range_zero] at small
      omega
    exact low mass rp (by omega) height (by unfold ExteriorRequired at req;omega) fit small
  have high : 24 ≤ rowPrefix μ 4 := by omega
  have second : 3 ≤ μ.rowLen 1 := by
    have := μ.rowLen_anti 1 2 (by decide)
    have := μ.rowLen_anti 1 3 (by decide)
    simp only [rowPrefix,Finset.sum_range_succ,Finset.sum_range_zero] at high
    omega
  have H : (2,0) ∈ μ := mem_iff_lt_colLen.mpr (by omega)
  have N : (1,1) ∈ μ := mem_iff_lt_rowLen.mpr (by omega)
  have D : 2 ≤ μ.colLen 2 := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr second)
  by_cases first : μ.colLen 1 = 2
  · by_cases lo : μ.colLen 0 ≤ 7
    · exact tip mass rp ru first height lo
    exact band size t (lower_radius ru (second_two (by omega) H N high (by omega) first))
  have B : 3 ≤ μ.colLen 1 := by have := mem_iff_lt_colLen.mp N;omega
  exact band size t (lower_radius ru (corner_two (by omega) H N high height B D))

theorem optimal {n r : ℕ} (size : 55+2*r = n) (rp : 1 ≤ r) (ru : r ≤ 2)
    (a : Tableau n (witness r)) : OptimalSplitSource a := by
  have self : (witness r).transpose = witness r := enlarged_self_transpose ..
  apply (optimal_iff_double_required (by omega) a self).mpr
  intro μ t req
  have mass : μ.card = 55+2*r := (show μ.card = n by simpa using (Fintype.card_congr t).symm).trans size.symm
  suffices Both (witness r) μ from ⟨(this true).2 _ _ t,(this false).2 _ _ t⟩
  by_cases short : μ.colLen 0 ≤ 2
  · exact two mass req short
  by_cases few : μ.colLen 0 ≤ 4
  · exact four mass (by omega) (by omega) few
  by_cases wide : max 2 (μ.rowLen 1)+2*r ≤ μ.rowLen 0
  · have A : μ.card = (witness r).card := mass.trans (weight r).symm
    exact enlarged_all_wide (m:=10) (b:=r/2) (s:=1+r%2) (by decide) (by omega)
      (by omega) μ A (by omega) (by omega)
      (Or.inl (mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (by omega : 2 < μ.colLen 0))))
  exact narrow size rp ru t req (by omega) (by omega)

theorem degree57 : Goal 57 :=
  ⟨_,_,optimal (r:=1) rfl (by decide) (by decide) (canonicalTableau _ (weight 1))⟩

theorem degree59 : Goal 59 :=
  ⟨_,_,optimal (r:=2) rfl (by decide) (by decide) (canonicalTableau _ (weight 2))⟩

#print axioms degree57
#print axioms degree59
end
end KiwiLean.S0047.FiniteCore.Radius
