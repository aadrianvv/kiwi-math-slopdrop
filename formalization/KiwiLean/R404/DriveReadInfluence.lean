import KiwiLean.R404.DriveReadBasic

/-! For any increasing event, the probability of a change by a
single coordinate flip is twice the first signed moment. -/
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

def influence (A : Set Config) (x : Site) :=
  (crit).real (errors A (turn x ⁻¹' A))

theorem turn_le (q : ω x = true) : turn x ω ≤ ω := by
  intro i
  by_cases e : i = x
  · simp [turn,e,q]
  simp [turn,e]

theorem le_turn (q : ω x = false) : ω ≤ turn x ω := by
  intro i
  by_cases e : i = x
  · simp [turn,e,q]
  simp [turn,e]

theorem change (up : Monotone (fun ω => ω ∈ A)) (x : Site) (ω : Config) :
    yes (errors A (turn x ⁻¹' A)) ω =
      sign x ω * yes A ω + sign x (turn x ω) * yes A (turn x ω) := by
  rw [sign_turn]
  by_cases p : ω ∈ A <;> by_cases q : turn x ω ∈ A <;> cases a : ω x <;>
    simp [yes,errors,p,q,sign,a]
  · exact (q (up (le_turn a) p)).elim
  exact (p (up (turn_le a) q)).elim

theorem correlation (m : MeasurableSet A) (up : Monotone (fun ω => ω ∈ A)) (x : Site) :
    influence A x = 2 * ∫ ω, sign x ω * yes A ω ∂crit := by
  let f := fun ω => sign x ω * yes A ω
  have b : Bounded f := (bounded_sign x).mul (bounded_yes m)
  have p := preserves x
  have eq := integral_map (μ:=crit) p.measurable.aemeasurable (f:=f) b.measured.aestronglyMeasurable
  rw [p.map_eq] at eq
  have q := p.measurable m
  have me : MeasurableSet (errors A (turn x ⁻¹' A)) := (m.diff q).union (q.diff m)
  have val : influence A x = ∫ ω, yes (errors A (turn x ⁻¹' A)) ω ∂crit := by
    rw [yes,integral_indicator me,setIntegral_const,smul_eq_mul,mul_one]
    rfl
  rw [val]
  simp only [change up]
  change (∫ ω, f ω + f (turn x ω) ∂crit) = 2 * ∫ ω, f ω ∂crit
  rw [integral_add b.integrable ((show Bounded (fun ω => f (turn x ω)) from
    ⟨b.measured.comp p.measurable, fun ω => b.small _⟩).integrable),← eq,two_mul]

#print axioms correlation

end Disclosure

end
end KiwiLean.R404.Triangular.Drive
