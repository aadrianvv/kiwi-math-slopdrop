import KiwiLean.R404.RingRoughFreeSplit
import KiwiLean.R404.TriangularArmTranslation
import KiwiLean.R404.Dec23GPSProductLayers

/-! Allocate an independent copy of the critical field to each cell.
Reading any deterministic choice of copies, with a different lattice
translation allowed in each copy, gives the original product law. -/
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

open ProbabilityTheory

abbrev Sheets := Site → Config

def independent := Measure.infinitePi (fun _ : Site => crit)

def select (i : Site → Site) (a : Sheets) : Config := fun x => a (i x) x

theorem select_preserving (i : Site → Site) :
    MeasurePreserving (select i) independent crit := by
  let μ := bernoulliMeasure true false critical
  let read := fun x : Site => fun ω : Config => ω (i x)
  have m : ∀ x, Measurable (read x) := fun x => measurable_pi_apply _
  have id (x : Site) : (crit).map (read x) = μ :=
    Measure.infinitePi_map_eval (fun _ : Site => μ) _
  have pick : MeasurePreserving (fun a : Sheets => fun x => read x (a x))
      independent crit := by
    refine ⟨Measurable.of_eval (fun x => (m x).comp (measurable_pi_apply x)),?_⟩
    unfold independent
    rw [Measure.infinitePi_map_pi _ m]
    simp_rw [id]
    rfl
  exact pick.comp (GPSLayers.transpose (fun _ _ : Site => μ))

def assemble (i t : Site → Site) (a : Sheets) :=
  select i (fun c => shiftConfig (-t c) (a c))

theorem assemble_preserving (i t : Site → Site) :
    MeasurePreserving (assemble i t) independent crit := by
  let f := fun c : Site => shiftConfig (-t c)
  have acts (c) : MeasurePreserving (f c) crit crit := measurePreserving_shiftConfig _ _
  have turn : MeasurePreserving (fun a : Sheets => fun c => f c (a c))
      independent independent := by
    refine ⟨Measurable.of_eval (fun c => (acts c).measurable.comp (measurable_pi_apply c)),?_⟩
    unfold independent
    rw [Measure.infinitePi_map_pi _ (fun c => (acts c).measurable)]
    simp_rw [fun c => (acts c).map_eq]
  exact (select_preserving i).comp turn

#print axioms assemble_preserving

end Mosaic

end
end KiwiLean.R404.Triangular.Drive
