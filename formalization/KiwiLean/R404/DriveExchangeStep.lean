import KiwiLean.R404.DriveExchangeMenu
import KiwiLean.R404.DriveExchangeSlice

/-! One step changes the scale in one cell. The test selected by an
external sample is the same at the two scales. Its law need only
converge individually. The exceptional set can vary with the step. -/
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

namespace Exchange
open ProbabilityTheory KiwiLean.R404.GPSRoom
variable {A B : Set Sheets} {a : Sheets}

open KiwiLean.R404.GPSRoom.Signals
variable {m : ℕ} {δ : ℝ} {M : Finset Signal}

def Step (M : Finset Signal) (n m : ℕ) (c : Site) (A B : Set Sheets) (e : ℝ) :=
  MeasurableSet A ∧ MeasurableSet B ∧
  ∃ (Z : Set Sheets) (r : ℝ), MeasurableSet Z ∧ 0 ≤ r ∧ 2*r + independent.real Z ≤ e ∧
    ∀ a ∉ Z, Read M n m r (slice c A a) (slice c B a)

theorem Step.cost {e : ℝ} (h : Step M n m c A B e) (s : Stable M δ n m) (p : 0 ≤ δ) :
    |independent.real A-independent.real B| ≤ e+δ := by
  obtain ⟨l,r,Z,d,z,q,small,ok⟩ := h
  have cmp := compare l r c z (show 0 ≤ 2*d+δ by positivity)
    (fun a h => (ok a h).price s)
  linarith

inductive Chain (M : Finset Signal) (n m : ℕ) (A : Set Sheets) :
    Set Sheets → ℕ → ℝ → Prop
  | start : Chain M n m A A 0 0
  | next {B C : Set Sheets} {l : ℕ} {d e : ℝ} {c : Site}
      (past : Chain M n m A B l d) (localStep : Step M n m c B C e) :
      Chain M n m A C (l+1) (d+e)

theorem Chain.cost {l : ℕ} {e : ℝ} (h : Chain M n m A B l e)
    (s : Stable M δ n m) (p : 0 ≤ δ) :
    |independent.real A-independent.real B| ≤ e+l*δ := by
  induction h with
  | start => simp
  | @next B C l d e c _ localStep ih =>
    refine (abs_sub_le _ (independent.real B) _).trans ((add_le_add ih (localStep.cost s p)).trans_eq ?_)
    push_cast
    ring

#print axioms Chain.cost

end Exchange

end Mosaic

end
end KiwiLean.R404.Triangular.Drive
