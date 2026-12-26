import KiwiLean.R404.DriveCellRecover
import KiwiLean.R404.DriveCellMonotone
import KiwiLean.R404.DriveCellResult

/-! An increasing one-color equivalent of the average-price criterion.
All the one-cell laws use the same color. The test on the product is
increasing even for panels that mix the two signs. -/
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

namespace White

variable {k : ℕ}

def marginal (n : ℕ) := (crit).map fun ω => record n ω true

theorem keep (n : ℕ) : Measurable (fun ω => record n ω true) :=
  (measurable_pi_apply true).comp (record_measurable n)

instance probability (n : ℕ) : IsProbabilityMeasure (marginal n) :=
  ⟨by rw [marginal,Measure.map_apply (keep n) MeasurableSet.univ,preimage_univ,measure_univ]⟩

def distribution (n : ℕ) := Measure.infinitePi (fun _ : Site => marginal n)

theorem restore (k : ℕ) : MeasurePreserving (decode (odd k)) (marginal (odd k)) (law (odd k)) := by
  refine ⟨decode_measurable _,?_⟩
  rw [marginal,Measure.map_map (decode_measurable _) (keep _)]
  simp only [Function.comp_def,recover,law]

theorem expand_preserving (k : ℕ) :
    MeasurePreserving (expand (odd k)) (distribution (odd k)) (product (odd k)) := by
  refine ⟨expand_measurable _,?_⟩
  unfold distribution expand product
  rw [Measure.infinitePi_map_pi (fun _ : Site => marginal (odd k))
    (f:=fun _ => decode (odd k)) (fun _ => decode_measurable _)]
  simp only [(restore k).map_eq]

theorem price [Fintype ι] (k : ℕ) (F : ι → Query) :
    (distribution (odd k)).real (success (odd k) F) = (product (odd k)).real (panel (odd k) F) :=
  (expand_preserving k).measureReal_preimage (panel_measurable _ F).nullMeasurableSet

def OneColorAverages :=
  ∀ {ι : Type} [Fintype ι] (F : ι → Query), Query.Free F →
    ∃ v, Mean (fun k => (distribution (odd k)).real (success (odd k) F)) v

theorem one_color_iff : OneColorAverages ↔ AveragePrices := by
  rw [← boundary_iff]
  constructor
  · intro h ι _ F free
    simpa only [price] using h F free
  intro h ι _ F free
  simp only [price]
  exact h F free

#print axioms one_color_iff

end White

end Mosaic

end
end KiwiLean.R404.Triangular.Drive
