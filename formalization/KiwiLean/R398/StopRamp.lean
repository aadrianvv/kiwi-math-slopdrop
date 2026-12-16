import KiwiLean.R398.StopReal

/-!
# An explicit occupation potential

Use the primitive of min(x/h,1) minus x²/(2π). Unlike a compactly
supported cutoff, its slope has the sign of cot(x/2) on both sides
of π. This makes the singular drift near the right endpoint helpful.
-/

namespace KiwiLean.R398.Arm.Transform.Stop

open KiwiLean.R404.Triangular Set Filter MeasureTheory Radial Real
open scoped Topology
noncomputable section

def ramp (h x : ℝ) := if x ≤ h then x^2/(2*h) else x-h/2
def rise (h x : ℝ) := if x ≤ h then x/h else 1
def psi (h : ℝ) (z : State) := ramp h z.angle - z.angle^2/(2*π)
def slope (h x : ℝ) := rise h x - x/π
def curve (h : ℝ) := 1/(2*h) - 1/(2*π)

theorem ramp_support {h : ℝ} (p : 0 < h) (x y : ℝ) :
    rise h x * (y-x) ≤ ramp h y - ramp h x := by
  by_cases a : x ≤ h
  · rw [rise,ite_eq_left a,ramp,ramp,ite_eq_left a]
    split
    next =>
      field_simp
      nlinarith [sq_nonneg (y-x)]
    next b =>
      field_simp
      nlinarith [sq_nonneg (h-x),mul_nonneg (sub_nonneg.mpr a)
        (sub_nonneg.mpr (le_of_not_ge b))]
  · rw [rise,ite_eq_right a,ramp,ramp,ite_eq_right a]
    split
    · field_simp
      nlinarith [sq_nonneg (y-h)]
    · linarith

theorem psi_initial {h : ℝ} (p : 0 < h) : psi h initial = 0 := by
  simp [psi,initial,ramp,p.le]

theorem psi_bound {h : ℝ} (p : 0 < h) (z : State) : psi h z ≤ 2*π := by
  have b : ramp h z.angle ≤ z.angle := by
    rw [ramp]
    split
    next le =>
      rw [div_le_iff₀ (by positivity)]
      nlinarith [z.range.1]
    next => linarith
  exact (sub_le_self _ (by positivity)).trans (b.trans z.range.2)

theorem psi_step {h : ℝ} (p : 0 < h) (z w : State) :
    slope h z.angle * dx z w - dx z w^2 ≤ psi h w - psi h z := by
  have q : dx z w^2/(2*π) ≤ dx z w^2 :=
    div_le_self (sq_nonneg _) (by linarith [two_le_pi])
  have eq : w.angle^2/(2*π)-z.angle^2/(2*π) =
      z.angle/π * dx z w + dx z w^2/(2*π) := by unfold dx;ring
  unfold slope psi
  have a : rise h z.angle * dx z w ≤ ramp h w.angle - ramp h z.angle :=
    ramp_support p _ _
  linarith only [q,eq,a]

theorem psi_layer {h : ℝ} {z w : State} (x : z.angle ≤ h) (y : w.angle ≤ h) :
    psi h w - psi h z = slope h z.angle * dx z w + curve h * dx z w^2 := by
  simp only [psi,ramp,slope,rise,ite_eq_left x,ite_eq_left y,curve,dx]
  ring

theorem curve_lower {h : ℝ} (p : 0 < h) (small : h ≤ 1) : 1 ≤ 4*h * curve h := by
  have r : 2*h ≤ π := by linarith [two_le_pi]
  unfold curve
  field_simp
  linarith

theorem slope_sign {h x : ℝ} (p : 0 < h) (small : h ≤ 1)
    (a : 0 ≤ x) (le : x ≤ π) : 0 ≤ slope h x ∧ slope h x ≤ 1 := by
  have f : 0 ≤ x/π := by positivity
  unfold slope rise
  split
  next b =>
    have u := div_le_div_of_nonneg_left a p (by linarith [two_le_pi] : h ≤ π)
    exact ⟨sub_nonneg.mpr u,by linarith [(div_le_one p).mpr b]⟩
  next =>
    exact ⟨sub_nonneg.mpr ((div_le_one pi_pos).mpr le),by linarith⟩

theorem slope_large {h x : ℝ} (small : h ≤ 1) (b : π ≤ x) (top : x ≤ 2*π) :
    -1 ≤ slope h x ∧ slope h x ≤ 0 := by
  rw [slope,rise,ite_eq_right (by linarith [two_le_pi] : ¬ x ≤ h)]
  constructor <;> linarith [(div_le_iff₀ pi_pos).mpr top,(one_le_div pi_pos).mpr b]

theorem slope_mid {h x : ℝ} (p : 0 < h) (far : h ≤ 2*x) (le : x ≤ 1/4) :
    1/4 ≤ slope h x := by
  have q : x/π ≤ 1/4 := (div_le_iff₀ pi_pos).mpr (by linarith [two_le_pi])
  unfold slope rise
  split
  · linarith [show 1/2 ≤ x/h from (le_div_iff₀ p).mpr (by linarith)]
  · linarith

theorem cot_mid {x : ℝ} (xp : 0 < x) (le : x ≤ 1/4) : 1 ≤ cot (x/2) * x := by
  have p := sin_pos_of_pos_of_lt_pi (show 0 < x/2 by linarith) (by linarith [two_le_pi])
  have c := cos_le_cos_of_nonneg_of_le_pi (show 0 ≤ x/2 by linarith)
    (show π/3 ≤ π by linarith [pi_pos]) (by linarith [two_le_pi])
  rw [cos_pi_div_three] at c
  rw [cot_eq_cos_div_sin,div_mul_eq_mul_div,one_le_div p]
  linarith only [mul_le_mul_of_nonneg_right c xp.le,sin_le (show 0 ≤ x/2 by linarith)]

end
end KiwiLean.R398.Arm.Transform.Stop
