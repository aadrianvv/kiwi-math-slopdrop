import KiwiLean.R404.TriangularModel

/-! Extracting the finite cylinder interface does not require the separate
probabilistic Harris argument. A reading event is the exact preimage of its
finite pattern image. -/
noncomputable section
open Set MeasureTheory
namespace KiwiLean.R404.Triangular

def ReadsColors (S : Set Site) (E : Set Config) : Prop :=
  ∀ ⦃ω ω' : Config⦄, Set.EqOn ω ω' S → (ω ∈ E ↔ ω' ∈ E)

theorem ReadsColors.measurableSet {S : Set Site} {E : Set Config} (h : ReadsColors S E)
    (hS : S.Finite) : MeasurableSet E := by
  let _ : Finite S := hS.to_subtype
  let read : Config → (S → Bool) := fun ω s => ω s.1
  have hm : Measurable read := Measurable.of_eval (fun s => measurable_pi_apply s.1)
  have he : E = read ⁻¹' (read '' E) := by
    refine Subset.antisymm (fun ω hω => ⟨ω,hω,rfl⟩) ?_
    rintro ω ⟨ν,hν,eq⟩
    exact (h (fun s hs => congrFun eq (⟨s,hs⟩ : S))).mp hν
  rw [he]
  exact hm (Set.to_countable _).measurableSet
end KiwiLean.R404.Triangular
