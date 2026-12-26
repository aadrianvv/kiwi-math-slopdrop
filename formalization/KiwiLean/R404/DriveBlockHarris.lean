import KiwiLean.R404.DriveBlockToggle
import KiwiLean.R404.DriveBlockForce

/-! Harris comparison with the signed local circuit observable.
If the two extreme recolorings can be enforced by corresponding
circuits, the circuit covariance dominates the whole refill cost. -/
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


theorem white_up (z : Site) (t : ℕ) : IsUpperSet (white z t) := by
  rintro ω ν le ⟨C,c⟩
  exact ⟨C,fun x m => le_antisymm (Bool.le_true _) ((show ω x = true from c m).symm.le.trans (le x))⟩

theorem black_down (z : Site) (t : ℕ) : IsUpperSet (black z t)ᶜ := by
  intro ω ν le h m
  have rev : flipColors ν ≤ flipColors ω := by
    intro x
    have := le x
    cases p : ω x <;> cases q : ν x <;> simp [flipColors,p,q] at this ⊢
    exact this
  exact h (white_up z t rev m)

theorem white_harris (up : IsUpperSet A) (loc : SiteLocal S A) (fin : S.Finite)
    (z : Site) (t : ℕ) :
    Exact.mass A * Exact.mass (white z t) ≤ Exact.mass (A ∩ white z t) :=
  critical_harris fin (finite_boxAround z t) up (white_up z t) loc
    (fun _ _ h => white_local (fun i m => h i m))

theorem black_harris (up : IsUpperSet A) (loc : SiteLocal S A) (fin : S.Finite)
    (z : Site) (t : ℕ) :
    Exact.mass (A ∩ black z t) ≤ Exact.mass A * Exact.mass (white z t) := by
  have h := critical_harris fin (finite_boxAround z t) up (black_down z t) loc
    (fun _ _ h => not_congr (black_local (fun i m => h i m)))
  rw [measureReal_compl (black_measured z t),probReal_univ,← Set.sdiff_eq] at h
  have eq := measureReal_sdiff_add_inter (μ:=crit) (s:=A) (black_measured z t)
  rw [← balanced]
  unfold Exact.mass
  linarith

def Shields (A : Set Config) (U : Set Site) (z : Site) (t : ℕ) :=
  force U true A ∩ white z t ⊆ A ∧ A ∩ black z t ⊆ force U false A

theorem harris (up : IsUpperSet A) (loc : SiteLocal S A) (fin : S.Finite)
    (shield : Shields A U z t) :
    loss A U * Exact.mass (white z t) ≤
      Exact.mass (A ∩ white z t) - Exact.mass (A ∩ black z t) := by
  have h := white_harris (upper up U true) (local_force loc U true) fin z t
  have l := black_harris (upper up U false) (local_force loc U false) fin z t
  refine (mul_le_mul_of_nonneg_right (oscillation up loc fin U) measureReal_nonneg).trans ?_
  rw [sub_mul]
  exact sub_le_sub (h.trans (measureReal_mono (fun _ m => ⟨shield.1 m,m.2⟩)))
    ((measureReal_mono (s₁:=A ∩ black z t) (s₂:=force U false A ∩ black z t)
      (fun _ m => ⟨shield.2 m,m.2⟩)).trans l)

#print axioms harris

end Circuit

end Disclosure

end
end KiwiLean.R404.Triangular.Drive
