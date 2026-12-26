import KiwiLean.R404.DriveOutsideDual
import KiwiLean.R404.DriveOutsidePrices

/-! One-cell price certificates on the actual fresh field. For each
side of an exchange the ambient domain, signs of exterior colours,
arcs and possible neutral excursions may all differ. -/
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

namespace Outside
variable {U V A B L S J K : Set Site}

open KiwiLean.R404.GPSRoom KiwiLean.R404.GPSRoom.Signals

open Rhombus Rhombus.ArcRead
variable {k : ℕ} {d : ℤ} {T : Query}

open PivotalAngle
variable {e : ℝ} {Y Z : Set Config} {m : ℕ}

def sign (b : Bool) (Y : Set Config) := if b then Y else Yᶜ

def Certificate (k n : ℕ) (T : Query) (Y : Set Config) (e : ℝ) :=
  let U := square (odd (k*n))
  let J := bank k n T.P
  let K := bank k n T.Q
  let b := T.color
  ∃ (L A B L' A' B' J' K' : Set Site) (D : Pointed U) (z : Triple),
    Y = sign b (passage L U A B b) ∧
    (∀ ω, ω ∈ passage L U A B b ∨ ω ∈ passage L' U A' B' (!b)) ∧
    Bounds U L A B J K ∧ Bounds U L' A' B' J' K' ∧ Ordered D z J K J' K' ∧
    Exact.mass (obstruction L U J K b) + Exact.mass (obstruction L' U J' K' (!b)) ≤ e

theorem Certificate.approx (h : Certificate k n T Y e) :
    Exact.mass (errors Y (ballot k T n)) ≤ e := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,rfl,cov,p,q,ord,cost⟩ := h
  have eq (b : Bool) (Y Z : Set Config) : errors (sign b Y) (sign b Z) = errors Y Z := by
    cases b <;> simp only [sign,Bool.false_eq_true,ite_false,ite_true,errors]
    tauto_set
  change Exact.mass (errors _ (sign T.color (probe k T n))) ≤ e
  rw [eq]
  exact (paired cov p q ord).trans cost

theorem read_one {F : Finset Query} (h : T ∈ F)
    (l : Certificate k n T Y e) (r : Certificate k m T Z e) :
    Exchange.Read (F.image (ballot k)) n m e Y Z :=
  ⟨_,Finset.mem_image_of_mem _ h,l.approx,r.approx⟩

#print axioms read_one

end Outside

end Mosaic

end
end KiwiLean.R404.Triangular.Drive
