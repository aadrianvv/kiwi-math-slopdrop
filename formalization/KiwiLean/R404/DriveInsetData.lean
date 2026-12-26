import KiwiLean.R404.DriveInsetLinks
import KiwiLean.R404.DriveCellWhiteLaw

/-! These white boundary observations in the inset rhombi are exactly
independent and identically distributed at their own, smaller side. -/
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

namespace Inset
open White

variable {m w : ℕ}

def data (n m w : ℕ) (ω : Config) : ArrayData := fun c => trace n m w ω c true

theorem localized (h : ∀ x ∈ square m, ω x = ν x) : record m ω = record m ν := by
  funext b x y
  have eq : square m ∩ bit ω b = square m ∩ bit ν b := by
    ext z
    exact ⟨fun a => ⟨a.1,(h z a.1).symm.trans a.2⟩,
      fun a => ⟨a.1,(h z a.1).trans a.2⟩⟩
  simp only [record,eq]

theorem data_local (h : ∀ x ∈ hole n m w c, ω x = ν x) :
    data n m w ω c = data n m w ν c := by
  unfold data trace
  apply congrArg (fun t : Table => t true)
  apply localized
  intro x a
  exact h _ (by rwa [hole,mem_ofPred_eq,neg_add_cancel_left])

theorem data_preserving (g : Gap n m w) :
    MeasurePreserving (data n m w) crit (distribution m) := by
  have proj : Measurable (data n m w) :=
    Measurable.of_eval (fun c =>
      (keep m).comp (measurePreserving_shiftConfig critical (corner n w c)).measurable)
  let f := assemble (index n) (corner n w)
  have pres : MeasurePreserving f independent crit := assemble_preserving ..
  have eq : data n m w ∘ f = fun a : Sheets => fun c => record m (a c) true := by
    funext a c
    simp only [Function.comp_apply,data,trace]
    apply congrArg (fun t : Table => t true)
    apply localized
    intro x h
    have e : corner n w c+x ∈ hole n m w c := by
      rwa [hole,mem_ofPred_eq,neg_add_cancel_left]
    simp only [shiftConfig,f,assemble,select,locate (included g e),neg_add_cancel_left]
  refine ⟨proj,?_⟩
  rw [← pres.map_eq,Measure.map_map proj pres.measurable,eq]
  exact Measure.infinitePi_map_pi (fun _ : Site => crit) (f:=fun _ ω => record m ω true)
    (fun _ => keep m)

#print axioms data_preserving

end Inset

end Mosaic

end
end KiwiLean.R404.Triangular.Drive
