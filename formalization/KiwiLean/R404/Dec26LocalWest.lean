import KiwiLean.R404.Dec26ExteriorTail
import KiwiLean.R398.ArmDomain

/-! Literal original-color reaches from an arbitrary interval or union of
intervals of the west side of an integer rhombus. Both endpoint conventions
are exact, including the diagonal step at the bottom of the run. -/
namespace KiwiLean.R404.Triangular.Drive.ArcRead
open KiwiLean.R398.Arm Set
noncomputable section

def axialBox (n : ℕ) : Set Site :=
  {x | -(n:ℤ) ≤ x.1 ∧ x.1 ≤ (n:ℤ) ∧ -(n:ℤ) ≤ x.2 ∧ x.2 ≤ (n:ℤ)}
def westExterior (n : ℕ) (l h : ℤ) : Set Site :=
  {y | y.1 = -(n:ℤ)-1 ∧ l ≤ y.2 ∧ y.2 ≤ h}
def westPort (n : ℕ) (l h : ℤ) : Set Site :=
  {x | x.1 = -(n:ℤ) ∧ l-1 ≤ x.2 ∧ x.2 ≤ h}

theorem west_neighbor {n : ℕ} {l h : ℤ} (lh : l ≤ h) {x : Site} (xv : x ∈ axialBox n) :
    (∃ s ∈ westExterior n l h, adjacent s x) ↔ x ∈ westPort n l h := by
  constructor
  · rintro ⟨s,⟨sq,sl,sh⟩,ad⟩
    obtain ⟨xl,xh,_,_⟩ := xv
    change x.1 = -(n:ℤ) ∧ l-1 ≤ x.2 ∧ x.2 ≤ h
    change s.1 = -(n:ℤ)-1 at sq
    simp only [adjacent,abs_eq (by norm_num : (0:ℤ) ≤ 1)] at ad
    omega
  rintro ⟨xx,lo,hi⟩
  by_cases le : l ≤ x.2
  · refine ⟨(-(n:ℤ)-1,x.2),⟨rfl,le,hi⟩,?_⟩
    apply Or.inl
    simp [xx]
  refine ⟨(-(n:ℤ)-1,l),⟨rfl,le_rfl,lh⟩,Or.inr (Or.inr ⟨?_,?_⟩)⟩
  · dsimp; omega
  simp [xx]

theorem west_selected_literal {n : ℕ} {l h : ℤ} (lh : l ≤ h) {x : Site}
    (inside : x ∈ axialBox n) (ω : Config) :
    x ∈ wire (openSites ω ∩ axialBox n) (westExterior n l h) ↔
      ∃ y ∈ westPort n l h, Walk (openSites ω ∩ axialBox n) x y := by
  constructor
  · intro hx
    rcases wire_last.mp hx with bank | ⟨s,hs,y,sy,p⟩
    · have a := inside.1
      have b := bank.1
      change x.1= -(n:ℤ)-1 at b
      omega
    exact ⟨y,(west_neighbor lh p.1.2).mp ⟨s,hs,sy⟩,walk_reverse p⟩
  rintro ⟨y,hy,p⟩
  obtain ⟨s,hs,sy⟩ := (west_neighbor lh p.target_mem.2).mpr hy
  exact wire_last.mpr (Or.inr ⟨s,hs,y,sy,walk_reverse p⟩)

/-- One color field, arbitrary possibly overlapping intervals: this is equality
of **events**, not an equality or a product of one-segment probabilities. -/
theorem west_subsets_literal {ι : Type*} (l h : ι → ℤ) (lh : ∀ i,l i ≤ h i)
    {n : ℕ} {P : Set Site} (pin : P ⊆ axialBox n) :
    {ω | ¬Disjoint P (wire (openSites ω ∩ axialBox n) (⋃ i,westExterior n (l i) (h i)))} =
      ⋃ i, {ω | ∃ x ∈ P, ∃ y ∈ westPort n (l i) (h i),
        Walk (openSites ω ∩ axialBox n) x y} := by
  rw [wire_hit_iUnion]
  apply iUnion_congr
  intro i
  ext ω
  simp only [mem_ofPred_eq, not_disjoint_iff]
  constructor
  · rintro ⟨x,hx,p⟩
    exact ⟨x,hx,(west_selected_literal (lh i) (pin hx) ω).mp p⟩
  rintro ⟨x,hx,p⟩
  exact ⟨x,hx,(west_selected_literal (lh i) (pin hx) ω).mpr p⟩

#print axioms west_neighbor
#print axioms west_selected_literal
#print axioms west_subsets_literal
end
end KiwiLean.R404.Triangular.Drive.ArcRead
