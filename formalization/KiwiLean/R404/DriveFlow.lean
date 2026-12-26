import KiwiLean.R404.DriveStability

/-! Canonical reverse radial Loewner solution and terminal-time control
on a compact subdisk. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

variable {a : ℝ → ℝ} {S T d : ℝ} {z : ℂ} {f g : ℝ → ℂ}

theorem flow_change (h : Solves a S z f) (j : Solves a T z g)
    (sp : 0 ≤ S) (tp : 0 ≤ T) (dp : 0 < d) (band : d ≤ 1-‖z‖) :
    ‖f 0 - g 0‖ ≤ 2/d*|T-S| *Real.exp (4/d^2*min S T) := by
  rcases le_total S T with le|le
  · rw [min_eq_left le,abs_of_nonneg (sub_nonneg.mpr le)]
    exact reverse_estimate h j sp le dp band
  rw [min_eq_right le,norm_sub_rev,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr le)]
  exact reverse_estimate j h tp le dp band

def curve (a : ℝ → ℝ) (T : ℝ) (z : ℂ) : ℝ → ℂ :=
  if h : ∃ f, Solves a T z f then Classical.choose h else 0

def flow (a : ℝ → ℝ) (T : ℝ) (z : ℂ) := curve a T z 0

theorem curve_solves (tp : 0 ≤ T) (hz : ‖z‖ < 1) (ca : ContinuousOn a (Icc 0 T)) :
    Solves a T z (curve a T z) := by
  have h := solve tp hz ca
  rw [curve,dite_eq_left h]
  exact Classical.choose_spec h

theorem flow_unique (tp : 0 ≤ T) (hz : ‖z‖ < 1) (ca : ContinuousOn a (Icc 0 T))
    (h : Solves a T z f) : f 0 = flow a T z := by
  have e := reverse_estimate h (curve_solves tp hz ca) tp le_rfl (sub_pos.mpr hz) le_rfl
  simpa [flow,sub_eq_zero] using e

#print axioms flow_unique

end
end KiwiLean.R404.Triangular.Drive
