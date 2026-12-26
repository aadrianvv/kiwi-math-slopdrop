import KiwiLean.R404.DriveCellAnchors

/-! Joint limits of the actual boundary law on finite families of
contacts. The west segments share their upper endpoint, the other
boundary segments share a site, and the query colors agree. -/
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

open Rhombus Rhombus.ArcRead
variable {k : ℕ} {a d : ℤ}

namespace Contact

open KiwiLean.R404.GPSRoom.Signals

variable [Fintype ι] {F : ι → Query}

theorem mass (boardEq : ∀ i, (F i).D = board k)
    (p : ∀ i, Side k (F i).P) (q : ∀ i, Side k (F i).Q) (n : ℕ) :
    (law (odd (k*n))).real (⋂ i, test k n (F i)) = Exact.mass (Query.panel F n) := by
  have me : MeasurableSet (⋂ i, test k n (F i)) := by
    apply MeasurableSet.iInter
    intro i
    unfold test
    split
    · exact hit_measurable ..
    exact (hit_measurable ..).compl
  have mp : MeasurePreserving (record (odd (k*n))) crit (law (odd (k*n))) :=
    ⟨record_measurable _,rfl⟩
  have eq : record (odd (k*n)) ⁻¹' (⋂ i, test k n (F i)) =
      shiftConfig (offset k n) ⁻¹' Query.panel F n := by
    ext ω
    simp only [mem_preimage,mem_iInter,Query.panel,mem_ofPred_eq]
    exact forall_congr' fun i => test_iff (boardEq i) (p i) (q i)
  rw [← mp.measureReal_preimage me.nullMeasurableSet,eq,
    (measurePreserving_shiftConfig _ _).measureReal_preimage (Query.panel_ms F n).nullMeasurableSet]
  rfl

theorem limits (west : ∀ i, F i ∈ Margin.family k d x b)
    (edge : ∀ i, Side k (F i).P) :
    ∃ L, Tendsto (fun n => (law (odd (k*n))).real (⋂ i, test k n (F i))) atTop (𝓝 L) := by
  let S := Finset.univ.image fun i => (F i).vote
  have sub (A) (m : A ∈ S) : A ∈ Margin.tests k d x b := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp m
    exact ⟨_,west i,rfl⟩
  obtain ⟨L,hL⟩ := (Margin.prices k d x b).2 S sub
  have eq : common S = Query.panel F := by
    ext n ω
    simp only [S,Query.panel,common,mem_ofPred_eq,Finset.forall_mem_image,Finset.mem_univ,true_implies]
  choose a _ boardEq sideEq _ _ using west
  have q (i) : Side k (F i).Q := by
    rw [sideEq]
    exact Or.inl ⟨rfl,Or.inl rfl⟩
  rw [eq] at hL
  exact ⟨L,hL.congr fun n => (mass boardEq edge q n).symm⟩

#print axioms limits

end Contact

end Mosaic

end
end KiwiLean.R404.Triangular.Drive
