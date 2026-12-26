import KiwiLean.R404.TriangularPaths

/-! Wiring several exterior sets together creates no extra **one-ended**
source-to-target event: take the last wired vertex of the literal path.
No independence or disjointness between exterior pieces is needed. The
identity does not say that two differently marked connections are independent. -/
namespace KiwiLean.R404.Triangular.Drive.ArcRead
open Set
open scoped Classical
noncomputable section

/-- Literally the set underlying Peel.future when U = openSites ω ∩ V. -/
def wire (U W : Set Site) : Set Site := {x | ∃ y ∈ W, Walk (U ∪ W) y x}

/-- Disjoint labels and/or closed-source vertices may occur earlier on the path;
only its final departure from the wired set is relevant. -/
theorem wire_last {U W : Set Site} {x : Site} :
    x ∈ wire U W ↔ x ∈ W ∨ ∃ s ∈ W, ∃ t, adjacent s t ∧ Walk U t x := by
  constructor
  · rintro ⟨s,hs,_,path⟩
    induction path with
    | refl => exact Or.inl hs
    | @tail a b _ step ih =>
      rcases step.2 with good|wired
      · rcases ih with A|⟨r,rr,t,rt,p⟩
        · exact Or.inr ⟨a,A,b,step.1,Walk.refl good⟩
        exact Or.inr ⟨r,rr,t,rt,p.tail step.1 good⟩
      exact Or.inl wired
  rintro (here | ⟨s,hs,t,st,p⟩)
  · exact ⟨x,here,Walk.refl (Or.inr here)⟩
  exact ⟨s,hs,((Walk.refl (Or.inr hs)).tail st (Or.inl p.1)).trans
    (p.mono subset_union_left)⟩

theorem wire_iUnion {ι : Type*} (U : Set Site) (W : ι → Set Site) :
    wire U (⋃ i,W i) = ⋃ i,wire U (W i) := by
  ext x
  constructor
  · intro hx
    rcases wire_last.mp hx with q | ⟨s,h,t,st,p⟩
    · obtain ⟨i,hit⟩ := mem_iUnion.mp q
      exact mem_iUnion.mpr ⟨i,wire_last.mpr (Or.inl hit)⟩
    obtain ⟨i,hit⟩ := mem_iUnion.mp h
    exact mem_iUnion.mpr ⟨i,wire_last.mpr (Or.inr ⟨s,hit,t,st,p⟩)⟩
  intro hx
  obtain ⟨i,hit⟩ := mem_iUnion.mp hx
  rcases wire_last.mp hit with q | ⟨s,h,t,st,p⟩
  · exact wire_last.mpr (Or.inl (mem_iUnion.mpr ⟨i,q⟩))
  exact wire_last.mpr (Or.inr ⟨s,mem_iUnion.mpr ⟨i,h⟩,t,st,p⟩)

/-- The positive union of genuine queries with a COMMON probe is one joint
wired hit on the same board. In particular no price factorization is assumed. -/
theorem wire_hit_iUnion {ι : Type*} (U : Config → Set Site) (W : ι → Set Site) (P : Set Site) :
    {ω | ¬Disjoint P (wire (U ω) (⋃ i,W i))} = ⋃ i, {ω | ¬Disjoint P (wire (U ω) (W i))} := by
  ext ω
  simp only [mem_ofPred_eq,mem_iUnion,wire_iUnion,not_disjoint_iff]
  constructor
  · rintro ⟨x,xp,h⟩
    obtain ⟨i,hi⟩ := h
    exact ⟨i,x,xp,hi⟩
  rintro ⟨i,x,xp,xi⟩
  exact ⟨x,xp,i,xi⟩

#print axioms wire_last
#print axioms wire_iUnion
#print axioms wire_hit_iUnion
end
end KiwiLean.R404.Triangular.Drive.ArcRead
