import KiwiLean.S0047.FiniteCyclicSeven
import KiwiLean.S0047.FiniteTwistTable26

/-! Staircase seven itself settles degree 28. The eleven exceptional
cyclic leaves and the critical hook are covered by twisted allocations. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive YoungDiagram Shape Twist
set_option maxHeartbeats 3000000
set_option maxRecDepth 35000

theorem seven_source : staircase 7 = finiteSource 18 := by
  have E : (finiteSource 18).rowLens = [7,6,5,4,3,2,1] := by
    change (finiteSource 18).rowLens = finiteSourceRows 18
    exact rowLens_ofRowLens_eq_self (by decide : ∀ i ∈ finiteSourceRows 18, 0 < i)
  apply eq_of_rows
  intro i
  rw [staircase_rowLen,←readRow_rowLens,E]
  by_cases small : i < 7
  · interval_cases i <;>rfl
  have hs : ([7,6,5,4,3,2,1] : List ℕ)[i]? = none :=
    List.getElem?_eq_none (by simpa using Nat.le_of_not_gt small)
  simp [readRow,hs,Nat.sub_eq_zero_of_le (Nat.le_of_not_gt small)]

theorem seven_exceptions : ∀ v ∈ BaseCert.Seven.exceptions, 7 ≤ v.length ∧ table28.Hit v :=
  by decide +kernel

attribute [local irreducible] finiteSource finiteSourceRows signedMultiplicity staircase in
theorem seven_tall {μ : YoungDiagram} (t : Tableau 28 μ) (req : ExteriorRequired μ)
    (height : 3 ≤ μ.colLen 0) : Both (finiteSource 18) μ := by
  have area : μ.card = 28 := by simpa using (Fintype.card_congr t).symm
  have pos : 0 < μ.rowLen 0 := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (by omega : 0 < μ.colLen 0))
  have wide : 2 ≤ μ.rowLen 0 := by unfold ExteriorRequired at req;omega
  by_cases special : μ.rowLens ∈ BaseCert.Seven.exceptions
  · obtain ⟨len,hit⟩ := seven_exceptions _ special
    rw [length_rowLens] at len
    exact Scheme.signed valid28 area len wide hit
  by_cases critical : μ.rowLen 0 = 7 ∧ μ.rowLen 1 < 2
  · have one : μ.rowLen 1 = 1 := by
      have := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (by omega : 1 < μ.colLen 0))
      omega
    have tall : 7 ≤ μ.colLen 0 := by
      by_contra! h
      have H := rowPrefix_eq_card μ (k:=6) (by omega)
      have := μ.rowLen_anti 1 2 (by decide)
      have := μ.rowLen_anti 1 3 (by decide)
      have := μ.rowLen_anti 1 4 (by decide)
      have := μ.rowLen_anti 1 5 (by decide)
      simp only [rowPrefix,Finset.sum_range_succ,Finset.sum_range_zero] at H
      omega
    apply Scheme.signed valid28 area tall wide
    obtain ⟨k,E⟩ := Nat.exists_eq_add_of_le (by omega : 2 ≤ μ.colLen 0)
    have rows : μ.rowLens = 7::1::((List.range k).map (fun i => μ.rowLen (2+i))) := by
      unfold YoungDiagram.rowLens
      rw [E,List.range_add,List.map_append,List.map_map,←critical.1,←one]
      rfl
    rw [rows]
    exact Or.inr (Or.inl (by decide +kernel : table28.Accepts 7 1))
  have reg : Cut.RegularCyclicShape 7 μ := by
    refine ⟨mem_iff_lt_colLen.mpr height,mem_iff_lt_rowLen.mpr wide,?_⟩
    by_cases w : μ.rowLen 0 = 7
    · exact Or.inl (mem_iff_lt_rowLen.mpr (by omega))
    exact Or.inr w
  have size : μ.card = (staircase 7).card := by rw [staircase_card,area]
  let r := canonicalTableau _ size
  rw [←seven_source]
  intro p
  exact Occurs.from_one (stairTableau 7) r (BaseCert.Seven.guarded reg special r p).ambient

attribute [local irreducible] finiteSource finiteSourceRows signedMultiplicity in
theorem degree_28_optimal (a : Tableau 28 (finiteSource 18)) : OptimalSplitSource a := by
  apply (optimal_iff_double_required (by decide) a (finiteSource_self_conjugate 18)).mpr
  intro μ t req
  by_cases low : μ.colLen 0 ≤ 2
  · obtain ⟨yes,no⟩ := finite_two_row_actual 18 (by decide) a t low
    refine ⟨yes,no.mpr ?_⟩
    have pos : 0 < μ.colLen 0 := by
      by_contra! h
      have z := rowPrefix_eq_card μ (k:=0) (by omega)
      have size : μ.card = 28 := by simpa using (Fintype.card_congr t).symm
      simp [rowPrefix,size] at z
    unfold ExteriorRequired at req
    omega
  have H := seven_tall t req (by omega)
  exact ⟨(H true).2 _ _ t,(H false).2 _ _ t⟩

#print axioms degree_28_optimal
end
end KiwiLean.S0047.FiniteCore
