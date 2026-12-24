import KiwiLean.R404.Dec24GPSClippedSlabs

/-! Literal geometry of a tiny Euclidean Cartesian half-open square
clipped by the triangular axial max-norm ball. -/
noncomputable section
namespace KiwiLean.R404.UnmarkedArea
open Set Filter Real MeasureTheory ProbabilityTheory

def cartesianAxial (z : ℝ × ℝ) : ℝ × ℝ := (z.1-z.2/Real.sqrt 3,2*z.2/Real.sqrt 3)
def deckNormals : Fin 4 → ℝ × ℝ := ![(1,0),(0,1),(1,-1/Real.sqrt 3),(0,2/Real.sqrt 3)]
def deckLower (r h : ℝ) (j : Fin 2 → ℝ) : Fin 4 → ℝ :=
  ![j 0*(2*h),j 1*(2*h),-r,-r]
def deckUpper (r h : ℝ) (j : Fin 2 → ℝ) : Fin 4 → ℝ :=
  ![(j 0+1)*(2*h),(j 1+1)*(2*h),r,r]
def deckOpenUpper : Fin 4 → Bool := ![true,true,false,false]
def cellCentre (h : ℝ) (j : Fin 2 → ℝ) : ℝ × ℝ := (j 0 *(2*h)+h,j 1*(2*h)+h)
def clippedDeckCell (r h : ℝ) (j : Fin 2 → ℝ) : Set (ℝ × ℝ) :=
  {z | ‖cartesianAxial z‖ ≤ r ∧ ∀ i:Fin 2, j i ≤ ![z.1,z.2] i / (2*h) ∧
        ![z.1,z.2] i / (2*h) < j i + 1}

theorem deckRead0 (z : ℝ × ℝ) : linearRead (deckNormals 0) z = z.1 := by
  change 1*z.1+0*z.2 = _; ring
theorem deckRead1 (z : ℝ × ℝ) : linearRead (deckNormals 1) z = z.2 := by
  change 0*z.1+1*z.2 = _; ring
theorem deckRead2 (z : ℝ × ℝ) : linearRead (deckNormals 2) z = (cartesianAxial z).1 := by
  change 1*z.1+(-1/Real.sqrt 3)*z.2 = z.1-z.2/Real.sqrt 3; ring
theorem deckRead3 (z : ℝ × ℝ) : linearRead (deckNormals 3) z = (cartesianAxial z).2 := by
  change 0*z.1+(2/Real.sqrt 3)*z.2 = 2*z.2/Real.sqrt 3; ring

theorem clippedDeckCell_eq (r : ℝ) {h : ℝ} (hp : 0 < h) (j : Fin 2 → ℝ) :
    clippedDeckCell r h j = affineSlabs deckNormals (deckLower r h j) (deckUpper r h j) deckOpenUpper := by
  ext z
  have pos : 0 < 2*h := by positivity
  change (‖cartesianAxial z‖≤r ∧ ∀ i:Fin 2, j i ≤ ![z.1,z.2] i / (2*h) ∧
        ![z.1,z.2] i / (2*h) < j i+1) ↔ _
  rw [Prod.norm_def,Real.norm_eq_abs, Real.norm_eq_abs,max_le_iff,abs_le,abs_le]
  constructor
  · rintro ⟨⟨a,b⟩,s⟩ i
    fin_cases i
    · change j 0*(2*h) ≤ linearRead (deckNormals 0) z ∧ linearRead (deckNormals 0) z < (j 0+1)*(2*h)
      rw [deckRead0]
      exact ⟨(le_div_iff₀ pos).mp (s 0).1,(div_lt_iff₀ pos).mp (s 0).2⟩
    · change j 1*(2*h) ≤ linearRead (deckNormals 1) z ∧ linearRead (deckNormals 1) z < (j 1+1)*(2*h)
      rw [deckRead1]
      exact ⟨(le_div_iff₀ pos).mp (s 1).1,(div_lt_iff₀ pos).mp (s 1).2⟩
    · change -r ≤ linearRead (deckNormals 2) z ∧ linearRead (deckNormals 2) z ≤ r
      rwa [deckRead2]
    · change -r ≤ linearRead (deckNormals 3) z ∧ linearRead (deckNormals 3) z ≤ r
      rwa [deckRead3]
  · intro test
    have H0 := test 0
    have H1 := test 1
    have H2 := test 2
    have H3 := test 3
    change j 0*(2*h) ≤ linearRead (deckNormals 0) z ∧ linearRead (deckNormals 0) z < (j 0+1)*(2*h) at H0
    change j 1*(2*h) ≤ linearRead (deckNormals 1) z ∧ linearRead (deckNormals 1) z < (j 1+1)*(2*h) at H1
    change -r ≤ linearRead (deckNormals 2) z ∧ linearRead (deckNormals 2) z ≤ r at H2
    change -r ≤ linearRead (deckNormals 3) z ∧ linearRead (deckNormals 3) z ≤ r at H3
    rw [deckRead0] at H0
    rw [deckRead1] at H1
    rw [deckRead2] at H2
    rw [deckRead3] at H3
    refine ⟨⟨H2,H3⟩,?_⟩
    intro i
    fin_cases i
    · exact ⟨(le_div_iff₀ pos).mpr H0.1,(div_lt_iff₀ pos).mpr H0.2⟩
    · exact ⟨(le_div_iff₀ pos).mpr H1.1,(div_lt_iff₀ pos).mpr H1.2⟩

theorem clipped_deck_cell_frontier {Ω : Type*} [MeasurableSpace Ω]
    (ρ : Measure Ω) [IsFiniteMeasure ρ] (area : Ω → FiniteMeasure (ℝ × ℝ))
    (ma : Measurable area) {h : ℝ} (hp : 0 < h) (r : ℝ) (j : Fin 2 → ℝ)
    (loff : ∀ i:Fin 4, 2 ≤ i → linearRead (deckNormals i) (cellCentre h j) ≠ -r)
    (hoff : ∀ i:Fin 4, 2 ≤ i → linearRead (deckNormals i) (cellCentre h j) ≠ r)
    (hinv : ∀ n : ℕ, IdentDistrib (fun w => (area w).map (rotationAbout (cellCentre h j) n)) area ρ ρ) :
    ∀ᵐ w ∂ρ, (area w : Measure (ℝ × ℝ)) (frontier (clippedDeckCell r h j)) = 0 := by
  have low : ∀ i, linearRead (deckNormals i) (cellCentre h j) ≠ deckLower r h j i := by
    intro i; fin_cases i
    · change linearRead (deckNormals 0) (cellCentre h j) ≠ j 0*(2*h)
      rw [deckRead0]; change j 0*(2*h)+h ≠ j 0*(2*h); linarith
    · change linearRead (deckNormals 1) (cellCentre h j) ≠ j 1*(2*h)
      rw [deckRead1]; change j 1*(2*h)+h ≠ j 1*(2*h); linarith
    · exact loff 2 (by decide)
    · exact loff 3 (by decide)
  have high : ∀ i, linearRead (deckNormals i) (cellCentre h j) ≠ deckUpper r h j i := by
    intro i; fin_cases i
    · change linearRead (deckNormals 0) (cellCentre h j) ≠ (j 0+1)*(2*h)
      rw [deckRead0]; change j 0*(2*h)+h ≠ (j 0+1)*(2*h); linarith
    · change linearRead (deckNormals 1) (cellCentre h j) ≠ (j 1+1)*(2*h)
      rw [deckRead1]; change j 1*(2*h)+h ≠ (j 1+1)*(2*h); linarith
    · exact hoff 2 (by decide)
    · exact hoff 3 (by decide)
  rw [clippedDeckCell_eq r hp j]
  exact rotation_invariant_area_slabs_frontier ρ area ma (cellCentre h j)
    deckNormals (deckLower r h j) (deckUpper r h j) deckOpenUpper low high hinv

#print axioms clipped_deck_cell_frontier
end KiwiLean.R404.UnmarkedArea
end
