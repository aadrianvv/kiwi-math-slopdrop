import KiwiLean.R404.DriveInsetOrder
import KiwiLean.R404.DriveInsetData
import KiwiLean.R404.DriveInsetFreeze

/-! The accepted samples are exactly the inverse image of an increasing
set of white boundary tables. Only the finitely many cells meeting
the given boards need to be inspected. -/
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

def above (F : ι → Query) (R S : ArrayData) := ∀ c ∈ cells F, below (R c) (S c)

def accept (F : ι → Query) (n m w : ℕ) (χ : Config) : Set ArrayData :=
  {R | ∃ ω ∈ paint F n m w χ, above F (data n m w ω) R}

theorem promote (le : above F R S) :
    R ∈ accept F n m w χ → S ∈ accept F n m w χ := by
  rintro ⟨ω,h,l⟩
  exact ⟨ω,h,fun c i _ _ a => le c i (l c i a)⟩

theorem untouched (F : ι → Query) (ω χ : Config) :
    data n m w (refresh (boards F n ∩ seam n m w) ω χ) = data n m w ω := by
  funext c
  apply data_local
  intro x h
  exact refresh_out (fun e => e.2 (mem_iUnion.mpr ⟨c,h⟩)) _ _

theorem upgrade (g : Gap n (odd k) w)
    (le : above F (data n (odd k) w ω) (data n (odd k) w ν)) :
    ω ∈ paint F n (odd k) w χ → ν ∈ paint F n (odd k) w χ := by
  let L := boards F n ∩ seam n (odd k) w
  have up : above F (data n (odd k) w (refresh L ω χ)) (data n (odd k) w (refresh L ν χ)) := by
    unfold L
    rwa [untouched,untouched]
  intro ok i
  apply lift_vote g (F i) (ω:=refresh L ω χ) (ν:=refresh L ν χ) _ _ (ok i)
  · intro t h q
    have e : t ∈ L := ⟨mem_iUnion.mpr ⟨i,h⟩,q⟩
    rw [refresh_in e,refresh_in e]
  intro c sub
  exact up c (address g F i (by unfold odd;omega) sub)

theorem exact_read (g : Gap n (odd k) w) (F : ι → Query) (χ : Config) :
    data n (odd k) w ⁻¹' accept F n (odd k) w χ = paint F n (odd k) w χ := by
  ext ω
  exact ⟨by rintro ⟨ν,h,l⟩;exact upgrade g l h,
    fun h => ⟨ω,h,fun _ _ _ _ a => a⟩⟩

#print axioms exact_read

end Inset

end Mosaic

end
end KiwiLean.R404.Triangular.Drive
