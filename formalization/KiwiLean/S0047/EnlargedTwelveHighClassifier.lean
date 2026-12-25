import KiwiLean.S0047.EnlargedTwelveThinPrefix

/-! A single classification for all high index-twelve nonhooks at
positive radius. Only the first two depths need the numeric prefix test.
The third depth either has a long marked band or is handled directly
by the closed corner. -/
namespace KiwiLean.S0047.TwelveResidual
noncomputable section
open OAI.Saxl Adaptive Marked YoungDiagram

def LongBand (μ : YoungDiagram) (r : ℕ) : Prop :=
  ∃ d : ℕ, 1 ≤ d ∧ d ≤ 4 ∧
    (28 ≤ rowPrefix μ d ∨
      23 ≤ rowPrefix μ d ∧ d+3 ≤ μ.colLen 0 ∧ d+2 ≤ μ.colLen 1) ∧
    boundCols 12 r d < rowPrefix μ.transpose (chosenDepth 12 d)

def ThinPrefix (μ : YoungDiagram) (r : ℕ) : Prop :=
  ∃ d : ℕ, 1 ≤ d ∧ d ≤ 2 ∧
    rowPrefix μ.transpose (chosenDepth 12 d) ≤ boundCols 12 r d ∧
    numericQ 12 r d (μ.colLen (chosenDepth 12 d-1)) = true

private theorem thin_or_band {μ : YoungDiagram} {r d : ℕ}
    (rp : 0 < r) (ru : r ≤ 20) (area : μ.card = 78+2*r)
    (H : (2,0) ∈ μ) (N : (1,1) ∈ μ) (dp : 0 < d) (du : d ≤ 2)
    (prev : d = 1 ∨ μ.rowLen 0 ≤ 27)
    (cross : 28 ≤ rowPrefix μ d ∨
      23 ≤ rowPrefix μ d ∧ d+3 ≤ μ.colLen 0 ∧ d+2 ≤ μ.colLen 1) :
    LongBand μ r ∨ ThinPrefix μ r := by
  by_cases head : rowPrefix μ.transpose (chosenDepth 12 d) ≤ boundCols 12 r d
  · exact Or.inr ⟨d,dp,du,head,thin_numeric rp ru area H N dp du prev head⟩
  · exact Or.inl ⟨d,dp,by omega,cross,by omega⟩

theorem high_classifier {μ : YoungDiagram} {r : ℕ}
    (rp : 0 < r) (ru : r ≤ 20) (area : μ.card = 78+2*r)
    (H : (2,0) ∈ μ) (N : (1,1) ∈ μ) (high : 28 ≤ rowPrefix μ 4) :
    (LongBand μ r ∨ ThinPrefix μ r) ∨
    (rowPrefix μ 3 ≤ 22 ∧ 5 ≤ μ.colLen 0) ∨
    (rowPrefix μ 2 ≤ 22 ∧ rowPrefix μ.transpose 4 ≤ 2*r+19) := by
  by_cases first : 28 ≤ rowPrefix μ 1
  · exact Or.inl (thin_or_band rp ru area H N (by decide : 0 < 1)
      (by decide) (Or.inl rfl) (Or.inl first))
  have prev : μ.rowLen 0 ≤ 27 := by simp [rowPrefix] at first; omega
  by_cases second : 28 ≤ rowPrefix μ 2
  · exact Or.inl (thin_or_band rp ru area H N (by decide : 0 < 2)
      (by decide) (Or.inr prev) (Or.inl second))
  have h0 := μ.colLen_anti 0 1 (by decide)
  by_cases short : μ.colLen 1 ≤ 4
  · have h3 := μ.colLen_anti 1 3 (by decide)
    have A := corner_bound (by decide : 0 < 2) (by omega : rowPrefix μ 2 ≤ 27) 3
    refine Or.inl (Or.inl ⟨4,by decide,by decide,Or.inl high,?_⟩)
    change 2*r+3+3*5 < rowPrefix μ.transpose 3
    omega
  by_cases wide : 23 ≤ rowPrefix μ 2
  · exact Or.inl (thin_or_band rp ru area H N (by decide : 0 < 2)
      (by decide) (Or.inr prev) (Or.inr ⟨wide,by omega,by omega⟩))
  have cut : rowPrefix μ 2 ≤ 22 := by omega
  have height : 6 ≤ μ.colLen 0 := by
    have A := corner_bound (by decide : 0 < 2) cut 0
    simp only [rowPrefix,Finset.sum_range_zero] at A
    omega
  by_cases three : rowPrefix μ 3 ≤ 22
  · exact Or.inr (Or.inl ⟨three,by omega⟩)
  by_cases head : rowPrefix μ.transpose 4 ≤ 2*r+19
  · exact Or.inr (Or.inr ⟨cut,head⟩)
  refine Or.inl (Or.inl ⟨3,by decide,by decide,Or.inr ⟨by omega,by omega,by omega⟩,?_⟩)
  change 2*r+3+4*4 < rowPrefix μ.transpose 4
  omega

theorem high_routes {μ : YoungDiagram} {r : ℕ}
    (rp : 0 < r) (ru : r ≤ 20) (area : μ.card = 78+2*r)
    (H : (2,0) ∈ μ) (N : (1,1) ∈ μ) (high : 28 ≤ rowPrefix μ 4) :
    LongBand μ r ∨ ThinPrefix μ r ∨
    (rowPrefix μ 3 ≤ 22 ∧ 5 ≤ μ.colLen 0) ∨
    (∃ ps l lo, certified μ r ps l lo ∧ Clearance ps) ∨
    packedDirect μ r ∨ (r = 19 ∧ packedTwisted μ) := by
  obtain (L | P) | D | ⟨C,B⟩ := high_classifier rp ru area H N high
  · exact Or.inl L
  · exact Or.inr (Or.inl P)
  · exact Or.inr (Or.inr (Or.inl D))
  · exact Or.inr (Or.inr (Or.inr (corner_integral ru area C B)))

#print axioms high_classifier
#print axioms high_routes
end
end KiwiLean.S0047.TwelveResidual
