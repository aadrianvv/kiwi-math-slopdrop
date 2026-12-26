import KiwiLean.R404.DriveBlockFreeze
import KiwiLean.R404.DriveBlockShield

/-! Arbitrary changes to an interior block, including adversarial
ones, are controlled by an independent refill in a larger block.
Use a deterministic filling to center the signed circuit statistic. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section
open GPSPlane.Cutoff.Moment GPSPlane.Cutoff.Moment.Seam
open GPSPlane.Cutoff.Moment.Banks GPSPlane.Cutoff.Moment.Banks.Exact RimRead

namespace Disclosure

local notation "crit" => siteLaw critical

variable {ι : Type} {n : ℕ} {D P Q : Rect} {c x y z : Site} {ω ν : Config} {b : Bool}

variable {A : Set Config} {W : Site → Set Config}

open KiwiLean.R404.GPSRoom

variable {B : Set Config} {U : Set Site} {F : Finset Site}

namespace Circuit
open KiwiLean.R398 (flipColors measurable_flipColors criticalLaw_map_flip)
variable {r t : ℕ} {S V : Set Site}


theorem erased (m : MeasurableSet B) (h : SiteLocal (boxAround z t)ᶜ B) :
    Exact.mass (B ∩ white z t) = Exact.mass (B ∩ black z t) := by
  let U := boxAround z t
  have eq : invert U ⁻¹' (B ∩ white z t) = B ∩ black z t := by
    ext ω
    have old : invert U ω ∈ B ↔ ω ∈ B := h fun i e => by simp [invert,show i ∉ U from e]
    have flip : invert U ω ∈ white z t ↔ ω ∈ black z t :=
      white_local (ν:=flipColors ω) fun _ q => by simp [invert,U,q,flipColors]
    simp only [mem_preimage,mem_inter_iff,old,flip]
  rw [← eq,Exact.mass,Exact.mass,(preserves (finite_boxAround z t)).measureReal_preimage
    (m.inter (white_measured z t)).nullMeasurableSet]

theorem upper_charge (m : MeasurableSet A) (z : Site) (t : ℕ) :
    Exact.mass (A ∩ white z t) - Exact.mass (A ∩ black z t) ≤ 2*loss A (boxAround z t) := by
  let U := boxAround z t
  obtain ⟨ν,cost⟩ := freeze m U
  let B := frozen A U ν
  have id : Exact.mass (B ∩ white z t) = Exact.mass (B ∩ black z t) :=
    erased (frozen_meas m U ν) (frozen_off A U ν)
  have both {X Y : Set Config} (sub : X ⊆ Y ∪ errors A B) :
      Exact.mass X ≤ Exact.mass Y + loss A (boxAround z t) :=
    ((measureReal_mono sub).trans (measureReal_union_le ..)).trans (add_le_add le_rfl cost)
  have one := both (X:=A ∩ white z t) (Y:=B ∩ white z t) (by unfold errors;tauto_set)
  have two := both (X:=B ∩ black z t) (Y:=A ∩ black z t) (by unfold errors;tauto_set)
  linarith only [id,one,two]

def switchable (A : Set Config) (U : Set Site) := force U true A \ force U false A

theorem charge (up : IsUpperSet A) (loc : SiteLocal S A) (fin : S.Finite)
    (shield : Shields A U z t) :
    Exact.mass (switchable A U) * Exact.mass (white z t) ≤ 2*loss A (boxAround z t) := by
  have h := white_harris (upper up U true) (local_force loc U true) fin z t
  have l := black_harris (upper up U false) (local_force loc U false) fin z t
  refine le_trans ?_ (upper_charge (loc.measurableSet fin) z t)
  have eq : Exact.mass (switchable A U) = Exact.mass (force U true A) - Exact.mass (force U false A) :=
    measureReal_sdiff ((nested up U).1.trans (nested up U).2)
      ((local_force loc U false).measurableSet fin)
  rw [eq,sub_mul]
  exact sub_le_sub (h.trans (measureReal_mono (fun _ m => ⟨shield.1 m,m.2⟩)))
    ((measureReal_mono (s₁:=A ∩ black z t) (s₂:=force U false A ∩ black z t)
      (fun _ m => ⟨shield.2 m,m.2⟩)).trans l)

#print axioms charge

end Circuit

end Disclosure

end
end KiwiLean.R404.Triangular.Drive
