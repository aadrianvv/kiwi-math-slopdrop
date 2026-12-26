import KiwiLean.R404.DriveCellDecision

/-! Convergence for arbitrary fixed decisions based on the finite
record. The accepting words and the readings may be correlated. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section
open GPSPlane.Cutoff.Moment GPSPlane.Cutoff.Moment.Seam
open GPSPlane.Cutoff.Moment.Banks GPSPlane.Cutoff.Moment.Banks.Exact RimRead

namespace Mosaic

local notation "crit" => siteLaw critical

variable {ι : Type} {n : ℕ} {D P Q : Rect} {c x y z : Site} {ω ν : Config} {b : Bool}

namespace Decision

variable {Ω : Type} [MeasurableSpace Ω] {μ : ℕ → Measure Ω}
    [∀ n, IsProbabilityMeasure (μ n)] {E : ℕ → ι → Set Ω}


theorem Priced.classify [Fintype ι] (law : Priced μ E) (me : ∀ n i, MeasurableSet (E n i))
    (accept : Set (ι → Bool)) :
    ∃ p, Tendsto (fun n => (μ n).real (bits E n ⁻¹' accept)) atTop (𝓝 p) := by
  let s := accept.toFinite.toFinset
  let A := fun n u => {ω | bits E n ω = u}
  have eq (n) : bits E n ⁻¹' accept = ⋃ u ∈ s, A n u := by ext;simp [s,A]
  have off (n) : Set.PairwiseDisjoint (s : Set (ι → Bool)) (A n) := by
    intro i _ j _ ne
    exact disjoint_left.mpr fun _ h k => ne (Eq.trans (Eq.symm h) k)
  have am (n u) : MeasurableSet (A n u) := by
    have e : A n u = ⋂ i, {ω | bits E n ω i = u i} := by
      ext ω
      simp only [A,mem_ofPred_eq,mem_iInter,funext_iff]
    rw [e]
    apply MeasurableSet.iInter
    intro i
    cases b : u i
    · simp only [bits,decide_eq_false_iff_not]
      exact (me n i).compl
    simp only [bits,decide_eq_true_eq]
    exact me n i
  choose p hp using law.atom me
  refine ⟨_,(tendsto_finsetSum s (fun i _ => hp i)).congr ?_⟩
  intro n
  rw [eq,measureReal_biUnion_finset (off n) (fun u _ => am n u)]

#print axioms Priced.classify

end Decision

end Mosaic

end
end KiwiLean.R404.Triangular.Drive
