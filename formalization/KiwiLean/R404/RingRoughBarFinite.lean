import KiwiLean.R404.RingRoughBarAlgebra

/-! Closure under finite disjunction and conjunction of
composite observations. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical


namespace Banks.Exact.Bar

namespace Derived
variable {S : Set Signal} {ι : Type}

theorem finite (F : Finset ι) (G : ι → Signal) (ok : ∀ i ∈ F, Derived S (G i)) :
    Derived S (fun n => {ω | ∀ i ∈ F, ω ∈ G i n}) := by
  induction F using Finset.induction_on with
  | empty => simpa using (one (S:=S))
  | @insert i F _ ih =>
    rw [Finset.forall_mem_insert] at ok
    have eq (n) : {ω | ∀ j ∈ insert i F, ω ∈ G j n} =
        G i n ∩ {ω | ∀ j ∈ F, ω ∈ G j n} := by ext;simp
    simp only [eq]
    exact ok.1.both (ih ok.2)

theorem some (F : Finset ι) (G : ι → Signal) (ok : ∀ i ∈ F, Derived S (G i)) :
    Derived S (fun n => {ω | ∃ i ∈ F, ω ∈ G i n}) := by
  have eq (n) : {ω | ∃ i ∈ F, ω ∈ G i n} = {ω | ∀ i ∈ F, ω ∈ (G i n)ᶜ}ᶜ := by
    ext;simp
  simp only [eq]
  exact (finite F (fun i n => (G i n)ᶜ) (fun i hi => (ok i hi).neg)).neg

#print axioms some
end Derived

end Banks.Exact.Bar
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
