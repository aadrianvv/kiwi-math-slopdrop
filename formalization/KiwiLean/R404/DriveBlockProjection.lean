import KiwiLean.R404.DriveBlockObserved
import KiwiLean.R404.DriveBlockSymmetry

/-! Masked circuit scores on disjoint blocks are orthogonal. Their
correlations with the answer agree with the unmasked correlations. -/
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


def note (W : Site → Set Config) (t : ℕ) (z : Site) :=
  (queried W (boxAround z t)).indicator (signal z t)

variable (h : Search A W)
include h

theorem note_bound (t : ℕ) (z : Site) : Bounded (note W t z) :=
  (bounded z t).mask (observed h _)

theorem reduce {f : Config → ℝ} (m : Bounded f)
    (inv : ∀ ω, ω ∉ queried W (boxAround z t) → f (invert (boxAround z t) ω) = f ω) :
    (∫ ω, note W t z ω * f ω ∂crit) = ∫ ω, signal z t ω * f ω ∂crit := by
  have one := (note_bound h t z).mul m
  have two := (bounded z t).mul m
  rw [← sub_eq_zero,← integral_sub one.integrable two.integrable]
  have fin := finite_boxAround z t
  apply vanish fin (one.measured.sub two.measured)
  intro ω
  by_cases q : ω ∈ queried W (boxAround z t)
  · simp [note,q,(fixed h fin ω).mpr q]
  simp [note,q,mt (fixed h fin ω).mp q,inv ω q,odd]

theorem answer (t : ℕ) (z : Site) :
    (∫ ω, note W t z ω * yes A ω ∂crit) =
      Exact.mass (A ∩ white z t) - Exact.mass (A ∩ black z t) := by
  refine Eq.trans (reduce h (bounded_yes h.answer) ?_) (covariance h.answer z t)
  intro ω no
  simp only [yes,indicator_apply,(unseen h (finite_boxAround z t) no).1]

theorem off (e : Disjoint (boxAround x t) (boxAround y t)) :
    ∫ ω, note W t x ω * note W t y ω ∂crit = 0 := by
  have inv (ω) (no : ω ∉ queried W (boxAround x t)) :
      note W t y (invert (boxAround x t) ω) = note W t y ω := by
    simp only [note,indicator_apply,concealed h (finite_boxAround x t) no,same e.symm]
  rw [reduce h (note_bound h t y) inv]
  have fin := finite_boxAround y t
  apply vanish fin ((bounded x t).mul (note_bound h t y)).measured
  intro ω
  by_cases q : ω ∈ queried W (boxAround y t)
  · simp [note,q,(fixed h fin ω).mpr q,same e,odd]
  simp [note,q,mt (fixed h fin ω).mp q]

#print axioms answer
#print axioms off

end Circuit

end Disclosure

end
end KiwiLean.R404.Triangular.Drive
