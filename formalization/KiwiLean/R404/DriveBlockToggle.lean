import KiwiLean.R404.DriveReadUnion
import KiwiLean.R404.DriveReadArm

/-! Reflection of all colors in a finite patch. Its action on a
signed circuit event is a sign reversal on the same field. -/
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


def invert (U : Set Site) (ω : Config) : Config := fun x => if x ∈ U then !ω x else ω x

theorem preserves (h : U.Finite) : MeasurePreserving (invert U) crit crit := by
  induction U, h using Set.Finite.induction_on with
  | empty =>
    rw [show invert ∅ = id by funext ω x;simp [invert]]
    exact MeasurePreserving.id _
  | @insert x U out _ ih =>
    have eq : invert (insert x U) = turn x ∘ invert U := by
      funext ω i
      by_cases e : i = x
      · simp [turn,invert,e,out]
      simp [turn,invert,e]
    rw [eq]
    exact (Disclosure.preserves x).comp ih

def white (z : Site) (r : ℕ) := centeredTrialSuccess z r
def black (z : Site) (r : ℕ) := flipColors ⁻¹' white z r
def signal (z : Site) (r : ℕ) (ω : Config) := yes (white z r) ω - yes (black z r) ω

theorem white_local (h : EqOn ω ν (boxAround z r)) :
    ω ∈ white z r ↔ ν ∈ white z r := by
  have move {a b : Config} (e : EqOn a b (boxAround z r)) : a ∈ white z r → b ∈ white z r := by
    rintro ⟨C,c⟩
    exact ⟨C,fun x m => (e (C.boundary_subset_box m)).symm.trans (c m)⟩
  exact ⟨move h,move h.symm⟩

theorem black_local (h : EqOn ω ν (boxAround z r)) :
    ω ∈ black z r ↔ ν ∈ black z r :=
  white_local (ω:=flipColors ω) (ν:=flipColors ν) fun _ m => congrArg not (h m)

theorem white_measured (z : Site) (r : ℕ) : MeasurableSet (white z r) :=
  SiteLocal.measurableSet (fun _ _ h => white_local (fun i m => h i m)) (finite_boxAround z r)

theorem black_measured (z : Site) (r : ℕ) : MeasurableSet (black z r) :=
  measurable_flipColors (white_measured z r)

theorem balanced (z : Site) (r : ℕ) : Exact.mass (black z r) = Exact.mass (white z r) :=
  (show MeasurePreserving flipColors crit crit from ⟨measurable_flipColors,criticalLaw_map_flip⟩)
    |>.measureReal_preimage (white_measured z r).nullMeasurableSet

theorem bounded (z : Site) (r : ℕ) : Bounded (signal z r) := by
  refine ⟨((bounded_yes (white_measured z r)).measured).sub
    ((bounded_yes (black_measured z r)).measured),?_⟩
  intro ω
  by_cases a : ω ∈ white z r <;> by_cases b : ω ∈ black z r <;> norm_num [yes,signal,a,b]

#print axioms balanced
#print axioms bounded

end Circuit

end Disclosure

end
end KiwiLean.R404.Triangular.Drive
