import KiwiLean.S0047.EnlargedWideGap
import KiwiLean.S0047.StaircaseCyclicInduction

/-! No small-width or first-four-row bound is needed once the true triangular
regular sector is available. If subtracting the short arms from the singleton
columns retains two columns and three rows, only one hook width can be lost. -/
namespace KiwiLean.S0047.Shape
open OAI.Saxl
noncomputable section

theorem enlarged_of_regular_gap {m b s : ℕ} (hm : 4 ≤ m) (hs : 1 ≤ s)
    (R : Cut.CyclicRegularLevel m) (rp : 0 < 2*b+s-1) (μ : YoungDiagram)
    (deg : μ.card=(enlarged m b s hm hs).card)
    (room : μ.rowLen 1+2*(2*b+s-1)≤μ.rowLen 0)
    (two : 2+2*(2*b+s-1)≤μ.rowLen 0) (three : 0<μ.rowLen 2)
    (noncrit : 2≤μ.rowLen 1 ∨ μ.rowLen 0≠m+2*(2*b+s-1)) :
    Both (enlarged m b s hm hs) μ := by
  let k := 2*(2*b+s-1)
  let τ := removeSingletons μ k
  have E : hAdd τ (rect 1 k)=μ := restore_singletons room
  have sz : τ.card=(staircase m).card := by
    have H:=congrArg YoungDiagram.card E;rw [hAdd_card,rect_card,one_mul] at H
    rw [enlarged_card] at deg;dsimp [k] at H;omega
  have rows (i : ℕ) : μ.rowLen i=τ.rowLen i+(if i<1 then k else 0) := by
    have h:=congrArg (fun x : YoungDiagram => x.rowLen i) E
    simpa only [hAdd_row,rect_row] using h.symm
  have w : μ.rowLen 0=τ.rowLen 0+k := by simpa using rows 0
  have q : μ.rowLen 1=τ.rowLen 1 := by simpa using rows 1
  have j : μ.rowLen 2=τ.rowLen 2 := by simpa using rows 2
  have G : Cut.RegularCyclicShape m τ := by
    refine ⟨YoungDiagram.mem_iff_lt_rowLen.mpr (by omega),YoungDiagram.mem_iff_lt_rowLen.mpr (by dsimp [k] at w;omega),?_⟩
    rcases noncrit with H|H
    · exact Or.inl (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega))
    · exact Or.inr (by dsimp [k] at w;omega)
  apply enlarged_of_gap_residual hm hs rp μ room
  let V:=canonicalTableau τ sz
  intro p
  obtain ⟨f,nz⟩:=R τ G V p
  exact Occurs.from_one (stairTableau m) V (signedMultiplicity_of_cyclic V p f nz)

#print axioms enlarged_of_regular_gap
end
end KiwiLean.S0047.Shape
