import KiwiLean.S0047.FiniteDonorReach

/-! A donor known at the precise residual size suffices, even when some intermediate degrees are open. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape

attribute [local irreducible] finiteSource finiteSourceRows signedMultiplicity in
theorem routed_of_size {i : Fin 55} {μ : YoungDiagram}
    (t : Tableau (i.val+10) μ) {w : List ℕ} (H : Reach i w)
    (prior : ∀ j : Fin 55, 5 ≤ j.val → j.val+w.sum = i.val → Solved j)
    (R : Removable (columnShape w) μ) : Both (finiteSource i) μ := by
  obtain ⟨j,low,_,_,sz,step⟩ := H
  obtain ⟨fit,width,tail⟩ := R
  rw [source_as_rows,finiteSource_card] at sz
  have small : j.val+w.sum = i.val := by rw [columnShape_card] at sz;omega
  obtain ⟨ν,E,_⟩ := gap_split fit
  have size : ν.card = j.val+10 := by
    have Y : μ.card = i.val+10 := by simpa using (Fintype.card_congr t).symm
    rw [←E,hAdd_card] at Y
    omega
  have req : ExteriorRequired ν := by
    rw [←E,hAdd_row] at width
    simp only [←E,hAdd_row] at tail
    have height : 2 ≤ ν.colLen 0 := by
      by_contra! h
      have := rowLen_zero_of_height_le ν (by omega : ν.colLen 0 ≤ 1)
      have := ν.rowLen_anti 1 2 (by decide)
      omega
    unfold ExteriorRequired
    by_cases h : ν.colLen 0 = 2
    · have := rowLen_zero_of_height_le ν h.le
      omega
    omega
  let a := canonicalTableau _ (finiteSource_card j)
  let r := canonicalTableau ν size
  have P := (prior j low small a).double_required ν r req
  rw [←E,←source_as_rows]
  apply step
  intro q
  exact Occurs.from_one a r (by cases q <;> first | exact P.1 | exact P.2)

#print axioms routed_of_size
end
end KiwiLean.S0047.FiniteCore
