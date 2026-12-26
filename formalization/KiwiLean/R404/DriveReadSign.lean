import KiwiLean.R404.DriveCellTrace
import KiwiLean.R398.Dec23CriticalColorReversal

/-! Individual fair signs on the critical field. Coordinate reversal
preserves the law, and gives exact cancellation against observables
unchanged by that reversal. -/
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

open ProbabilityTheory

def turn (x : Site) (ω : Config) : Config := fun i => if i = x then !ω i else ω i
def sign (x : Site) (ω : Config) : ℝ := if ω x then 1 else -1

theorem preserves (x : Site) : MeasurePreserving (turn x) crit crit := by
  let f := fun (i : Site) (a : Bool) => if i = x then !a else a
  let p := bernoulliMeasure true false critical
  have m (i) : Measurable (f i) := Measurable.of_discrete
  have inv (i : Site) : p.map (f i) = p := by
    by_cases h : i = x
    · have eq : f i = Bool.not := by funext a;simp [f,h]
      have half : unitInterval.symm critical = critical := by
        apply Subtype.ext
        norm_num [critical,unitInterval.symm]
      simp only [eq,p,map_bernoulliMeasure,Bool.not_true,Bool.not_false]
      simp only [bernoulliMeasure_def,half,add_comm]
    have eq : f i = id := by funext a;simp [f,h]
    rw [eq,Measure.map_id]
  refine ⟨Measurable.of_eval (fun i => (m i).comp (measurable_pi_apply i)),?_⟩
  change (Measure.infinitePi (fun _ : Site => p)).map (fun ω i => f i (ω i)) = _
  rw [Measure.infinitePi_map_pi _ m]
  simp only [inv]
  rfl

theorem sign_measurable (x : Site) : Measurable (sign x) :=
  (Measurable.of_discrete (f:=fun a : Bool => if a then (1:ℝ) else -1)).comp
    (measurable_pi_apply x)

theorem sign_abs (x : Site) (ω : Config) : |sign x ω| = 1 := by
  unfold sign
  split <;> norm_num

theorem sign_turn (x : Site) (ω : Config) : sign x (turn x ω) = -sign x ω := by
  cases h : ω x <;> simp [sign,turn,h]

theorem sign_same (h : x ≠ y) (ω : Config) : sign x (turn y ω) = sign x ω := by
  simp [sign,turn,h]

theorem cancel {f : Config → ℝ} (m : Measurable f) (h : ∀ ω, f (turn x ω) = -f ω) :
    ∫ ω, f ω ∂crit = 0 := by
  have eq := integral_map (μ:=crit) (preserves x).measurable.aemeasurable
    (f:=f) m.aestronglyMeasurable
  rw [(preserves x).map_eq] at eq
  simp only [h,integral_neg] at eq
  linarith

#print axioms preserves
#print axioms cancel

end Disclosure

end
end KiwiLean.R404.Triangular.Drive
