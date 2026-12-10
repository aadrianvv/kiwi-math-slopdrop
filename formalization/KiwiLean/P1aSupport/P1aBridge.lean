module

public import KiwiLean.P1aSupport.P1aWitnessFlow
public import KiwiLean.P1aSupport.P1aGeneralPosition
public import KiwiLean.P1aSupport.P1aClones

@[expose] public section

open scoped BigOperators
namespace KiwiLean.P1a

abbrev Point {V : Type*} (X : Finset V) := {x // x ∈ X}

noncomputable def assignedCell {V P : Type*} [DecidableEq V] [DecidableEq P]
    {X : Finset V} (assign : Point X → P) (l : P) : Finset V :=
  (Finset.univ.filter (fun x => assign x=l)).image Subtype.val

theorem assignedCell_member {V P : Type*} [DecidableEq V] [DecidableEq P]
    {X : Finset V} (assign : Point X → P) (l : P) (v : V) :
    v ∈ assignedCell assign l ↔ ∃ x : Point X, x.val=v ∧ assign x=l := by
  simp only [assignedCell,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and,and_comm]

theorem assignedCells_disjoint {V P : Type*} [DecidableEq V] [DecidableEq P]
    {X : Finset V} (assign : Point X → P) {l m : P} (hne : l ≠ m) :
    Disjoint (assignedCell assign l) (assignedCell assign m) := by
  apply Finset.disjoint_left.mpr
  intro v hv hw
  obtain ⟨x,hx,hl⟩ := (assignedCell_member assign l v).mp hv
  obtain ⟨y,hy,hm⟩ := (assignedCell_member assign m v).mp hw
  have E : x=y := Subtype.ext (hx.trans hy.symm)
  exact hne (hl.symm.trans (E ▸ hm))

/-- The non-topological end of the prime partition argument, from the
actual fractional allocation and an explicit integral rounding interface.
The allocation's positive support must carry the weak separating
hyperplanes obtained in the limit. -/
theorem partition_from_limit_and_rounding
    {V P C : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [DecidableEq V] [Fintype P] [DecidableEq P] [Fintype C] [DecidableEq C]
    (X : Finset V) (col : V → C) (hGP : InGeneralPosition X)
    (d k : ℕ) (hd : 0 < d) (mass : P → Point X → ℝ)
    (hm : ∀ l x, 0 ≤ mass l x) (hPoint : ∀ x, ∑ l, mass l x = 1)
    (hCell : ∀ l, ∑ x, mass l x = k)
    (hCap : ∀ l, (d:ℝ) ≤ cappedMass (colorMass (fun x : Point X => col x.val) (mass l)))
    (hSep : ∀ l m : P, l ≠ m → ∃ (φ : V →ₗ[ℝ] ℝ) (c : ℝ), φ ≠ 0 ∧
      (∀ x, 0 < mass l x → c ≤ φ x.val) ∧ (∀ x, 0 < mass m x → φ x.val ≤ c))
    (hRound : ∀ w g : P → Point X → ℝ,
      (∀ l x, 0 ≤ w l x ∧ 0 ≤ g l x ∧ w l x+g l x = mass l x) →
      (∀ x, ∑ l, (w l x+g l x) = 1) →
      (∀ l i, colorMass (fun x : Point X => col x.val) (w l) i ≤ 1) →
      (∀ l, (∑ x, w l x)=(d:ℝ) ∧ (∑ x, g l x)=(k:ℝ)-(d:ℝ)) →
      ∃ assign : Point X → P, (∀ x, 0 < mass (assign x) x) ∧
        ∀ l, (assignedCell assign l).card = k ∧ d ≤ ((assignedCell assign l).image col).card) :
    ∃ assign : Point X → P,
      (∀ l, (assignedCell assign l).card = k ∧ d ≤ ((assignedCell assign l).image col).card) ∧
      ∀ l m : P, l ≠ m →
        Disjoint (convexHull ℝ (assignedCell assign l : Set V))
          (convexHull ℝ (assignedCell assign m : Set V)) := by
  obtain ⟨w,g,hSplit,hPoints,hColors,hCells⟩ :=
    fractional_witness_filler (fun x : Point X => col x.val) mass d k
      (by exact_mod_cast hd) hm hPoint hCell hCap
  obtain ⟨a,hPos,hCounts⟩ := hRound w g hSplit hPoints hColors hCells
  refine ⟨a,hCounts,?_⟩
  intro l m hne
  obtain ⟨φ,c,hNon,hL,hM⟩ := hSep l m hne
  have Hsub (z : P) : assignedCell a z ⊆ X := by
    intro v hv
    obtain ⟨x,rfl,_⟩ := (assignedCell_member a z v).mp hv
    exact x.property
  apply general_position_weakly_separated X _ _ hGP (Hsub l) (Hsub m) φ hNon c
  · intro v hv
    obtain ⟨x,rfl,hx⟩ := (assignedCell_member a l v).mp hv
    exact hL x (hx ▸ hPos x)
  · intro v hv
    obtain ⟨x,rfl,hx⟩ := (assignedCell_member a m v).mp hv
    exact hM x (hx ▸ hPos x)
  · exact assignedCells_disjoint a hne

#print axioms partition_from_limit_and_rounding
end KiwiLean.P1a
