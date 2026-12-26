import KiwiLean.R404.DriveInsetCylinder

/-! Unconditional independent approximation for all mixed panels.
The agreement is on the given lattice samples, and the witnesses
are increasing measurable tests of white boundary tables on
strictly interior rhombi with fixed positive relative clearances. -/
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

open Disclosure Disclosure.Circuit KiwiLean.R404.GPSRoom
variable {k : ℕ} {F : ι → Query} {χ : Config} {R S : ArrayData}

structure Classifier (F : ι → Query) (m : ℕ) (E : Set ArrayData) : Prop where
  measured : MeasurableSet E
  supported : ∀ ⦃R S⦄, crop F m R = crop F m S → R ∈ E → S ∈ E
  up : ∀ ⦃R S⦄, above F R S → R ∈ E → S ∈ E

theorem interior [Fintype ι] (F : ι → Query) {ε : ℝ} (p : 0 < ε) :
    ∃ K : ℕ, ∀ d : ℕ, 0 < d → ∃ E : ℕ → Set ArrayData, ∃ A : ℕ → Set Config,
      (∀ n, Classifier F (side K d n) (E n)) ∧ (∀ n, MeasurableSet (A n)) ∧
      close F A ε ∧ ∀ᶠ n in atTop,
        let m := side K d n
        let w := space K d n
        Gap n m w ∧ n/(2*(K+2)) ≤ w ∧
        MeasurePreserving (data n m w) crit (distribution m) ∧
        A n = data n m w ⁻¹' E n ∧ Exact.mass (A n) = (distribution m).real (E n) := by
  obtain ⟨K,h⟩ := frozen_fill F p
  refine ⟨K,?_⟩
  intro d dp
  obtain ⟨A,a,c,e⟩ := h d dp
  obtain ⟨N,big⟩ := eventually_atTop.mp e
  choose! χ eq using big
  let E := fun n => accept F n (side K d n) (space K d n) (χ n)
  refine ⟨E,A,fun n => ⟨measured ..,fun _ _ l => finite_check l,fun _ _ l => promote l⟩,
    a,c,?_⟩
  filter_upwards [margin K dp,eventually_ge_atTop N] with n ok q
  have pres := data_preserving ok.1
  have id : A n = data n (side K d n) (space K d n) ⁻¹' E n :=
    (eq n q).trans (exact_read ok.1 F (χ n)).symm
  refine ⟨ok.1,ok.2.1,pres,id,?_⟩
  rw [id]
  exact pres.measureReal_preimage (measured ..).nullMeasurableSet

#print axioms interior

end Inset

end Mosaic

end
end KiwiLean.R404.Triangular.Drive
