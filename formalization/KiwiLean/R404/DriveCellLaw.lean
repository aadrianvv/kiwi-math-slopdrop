import KiwiLean.R404.DriveCellRecord

/-! The input to the boundary graph is an independent product of one
law. This law observes nothing besides connections between perimeter
sites of a single rhombus. -/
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

variable {G : Records} {a : Sheets}

theorem record_measurable (n : ℕ) : Measurable (record n) := by
  have f := finite_Icc (0:ℤ) n
  have fin : (square n).Finite := by
    refine (f.prod f).subset ?_
    intro x h
    simp only [square,tile,mem_ofPred_eq,Prod.fst_zero,Prod.snd_zero,
      zero_mul,zero_add,one_mul] at h
    exact ⟨⟨h.1,h.2.1.le⟩,h.2.2.1,h.2.2.2.le⟩
  apply finite_local_measurable fin
  intro ω ν he
  funext b x y
  have eq : square n ∩ bit ω b = square n ∩ bit ν b := by
    ext z
    exact ⟨fun h => ⟨h.1,(he z h.1).symm.trans h.2⟩,
      fun h => ⟨h.1,(he z h.1).trans h.2⟩⟩
  simp only [record,eq]

def law (n : ℕ) := (crit).map (record n)

instance probability (n : ℕ) : IsProbabilityMeasure (law n) :=
  ⟨by rw [law,Measure.map_apply (record_measurable n) MeasurableSet.univ,preimage_univ,measure_univ]⟩

def product (n : ℕ) := Measure.infinitePi (fun _ : Site => law n)

theorem tables_preserving (n : ℕ) : MeasurePreserving (tables n) independent (product n) := by
  refine ⟨Measurable.of_eval (fun c => (record_measurable n).comp (measurable_pi_apply c)),?_⟩
  exact Measure.infinitePi_map_pi (fun _ : Site => crit) (f:=fun _ => record n)
    (fun _ => record_measurable n)

#print axioms tables_preserving

end Mosaic

end
end KiwiLean.R404.Triangular.Drive
