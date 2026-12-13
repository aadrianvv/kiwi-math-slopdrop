import KiwiLean.P6c.SparseSwap

/-! Exact internal/cross comparison decomposition, valid for either regime. -/
namespace KiwiLean.P6c.Join
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [PartialOrder V] [DecidableEq V]

private abbrev Internal (U : Type) [PartialOrder U] := {p : U × U // p.1 < p.2}

private abbrev Labels (C : Finset V) :=
  Internal ↥C ⊕ Internal ↥(Cᶜ) ⊕
    {p : ↥C × ↥(Cᶜ) // p.1.val < p.2.val ∨ p.2.val < p.1.val}

private def classify (C : Finset V) (p : Internal V) : Labels C :=
  if ha : p.val.1 ∈ C then
    if hb : p.val.2 ∈ C then Sum.inl ⟨(⟨p.val.1,ha⟩,⟨p.val.2,hb⟩),p.property⟩
    else Sum.inr (Sum.inr ⟨(⟨p.val.1,ha⟩,⟨p.val.2,mem_compl.mpr hb⟩),Or.inl p.property⟩)
  else
    if hb : p.val.2 ∈ C then
      Sum.inr (Sum.inr ⟨(⟨p.val.2,hb⟩,⟨p.val.1,mem_compl.mpr ha⟩),Or.inr p.property⟩)
    else Sum.inr (Sum.inl ⟨(⟨p.val.1,mem_compl.mpr ha⟩,⟨p.val.2,mem_compl.mpr hb⟩),p.property⟩)

private def unclassify (C : Finset V) : Labels C → Internal V
  | .inl p => ⟨(p.val.1.val,p.val.2.val),p.property⟩
  | .inr (.inl p) => ⟨(p.val.1.val,p.val.2.val),p.property⟩
  | .inr (.inr p) =>
    if h : p.val.1.val < p.val.2.val then ⟨(p.val.1.val,p.val.2.val),h⟩
    else ⟨(p.val.2.val,p.val.1.val),p.property.resolve_left h⟩

private theorem left_inverse (C : Finset V) : Function.LeftInverse (unclassify C) (classify C) := by
  rintro ⟨⟨a,b⟩,h⟩
  change a < b at h
  by_cases ha : a ∈ C <;> by_cases hb : b ∈ C <;>
    simp [unclassify,classify,ha,hb,h,not_lt_of_ge h.le]

private theorem right_inverse (C : Finset V) : Function.RightInverse (unclassify C) (classify C) := by
  rintro (⟨⟨a,b⟩,h⟩ | ⟨⟨a,b⟩,h⟩ | ⟨⟨a,b⟩,h⟩)
  · simp [unclassify,classify,a.property,b.property]
  · simp [unclassify,classify,mem_compl.mp a.property,mem_compl.mp b.property]
  · by_cases hab : a.val < b.val <;>
      simp [unclassify,classify,hab,a.property,mem_compl.mp b.property]

theorem comparison_decomposition (C : Finset V) :
    comparisonCount V = comparisonCount ↥C + comparisonCount ↥(Cᶜ) +
      Fintype.card {p : ↥C × ↥(Cᶜ) // p.1.val < p.2.val ∨ p.2.val < p.1.val} := by
  have hcard (U : Type) [PartialOrder U] [Fintype U] :
      Fintype.card (Internal U) = comparisonCount U := by
    unfold comparisonCount
    have changeInst (T : Type) (a b : Fintype T) : @Fintype.card T a = @Fintype.card T b := by
      rw [Subsingleton.elim a b]
    exact changeInst _ _ _
  let e : Internal V ≃ Labels C :=
    ⟨classify C,unclassify C,left_inverse C,right_inverse C⟩
  have h := Fintype.card_congr e
  unfold Labels at h
  rw [Fintype.card_sum,Fintype.card_sum,hcard,hcard,hcard,← add_assoc] at h
  exact h

#print axioms comparison_decomposition

end
end KiwiLean.P6c.Join
