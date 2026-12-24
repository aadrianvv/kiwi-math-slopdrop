import KiwiLean.R404.TriangularBoundedReservoirSelection

/-! Drop the impossible exterior codes before using a fixed number
of reservoirs. All nonempty measurable records are preserved verbatim. -/

noncomputable section

open Set Function MeasureTheory ProbabilityTheory
open scoped ENNReal Classical ProbabilityTheory

namespace KiwiLean.R404.Triangular.BoundedReservoirSelection

variable {b : ℕ} {M : Type*} (X : BoundedReservoirSelection b M)

abbrev ValidCode := {q : X.Code // X.Valid q}

instance [Fintype M] : Fintype X.ValidCode := Subtype.fintype _

theorem complete_mem_record (q : X.ValidCode) : X.complete q.val ∈ X.record q.val := by
  rw [record,ite_eq_left q.property]
  exact funext (X.complete_apply q.val)

theorem valid_covers : (⋃ q : X.ValidCode, X.record q.val) = finiteShell X.successful X.volume := by
  rw [← X.covers]
  ext ω
  constructor
  · intro h
    obtain ⟨q,hq⟩ := Set.mem_iUnion.mp h
    exact Set.mem_iUnion.mpr ⟨q.val,hq⟩
  · intro h
    obtain ⟨q,hq⟩ := Set.mem_iUnion.mp h
    exact Set.mem_iUnion.mpr ⟨⟨q,(X.valid_eqOn_of_mem hq).1⟩,hq⟩

def validPartition (p : Set.Icc (0:ℝ) 1) :
    ReservoirPartition (siteLaw p) X.successful X.volume X.ValidCode where
  record q := X.record q.val
  measurable_record q := X.measurable_record q.val
  disjoint_record := fun _ _ h => X.disjoint_record (fun he => h (Subtype.ext he))
  covers := X.valid_covers
  count q := X.count q.val
  exteriorMass q := X.exteriorMass q.val
  hiddenMass q := X.hiddenMass q.val
  measurable_hidden q := X.measurable_hiddenMass q.val
  mass_add := fun _ _ h => X.mass_add h
  independent_hidden := fun _ hm => X.independent_hidden p hm

#print axioms validPartition

end KiwiLean.R404.Triangular.BoundedReservoirSelection

