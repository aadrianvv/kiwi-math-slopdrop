import KiwiLean.R398.StopTaylor

/-!
# Cancellation of the first two moments

Subtract the two centered spatial moments. The order-Δ terms cancel
by the radial equation exactly. The remainder contains a pure clock
error, a mixed error, and a cubic angular error.
-/

namespace KiwiLean.R398.Arm.Transform.Stop

open KiwiLean.R404.Triangular Complex Set Filter MeasureTheory Radial
open scoped Real Topology
noncomputable section

def dt (z w : State) := w.clock - z.clock
def dx (z w : State) := w.angle - z.angle

def centered (z w : State) := dx z w - Real.cot (z.angle/2) * dt z w
def variance (z w : State) := dx z w ^ 2 - 6 * dt z w

def linearCoef (s : ℂ) (z : State) := decay s z.clock * first s z.angle
def quadraticCoef (s : ℂ) (z : State) := decay s z.clock * (second s z.angle / 2)

def residual (s : ℂ) (z w : State) :=
  signal s w - signal s z -
    (linearCoef s z * (centered z w : ℂ) + quadraticCoef s z * (variance z w : ℂ))

theorem cancel (s : ℂ) {z : State} (h : z.angle ∈ Ioo (0:ℝ) (2*π)) (w : State) :
    residual s z w =
      (decay s w.clock - linearTime s w.clock z.clock) * value s z.angle +
      (decay s w.clock - decay s z.clock) * (value s w.angle - value s z.angle) +
      decay s z.clock * (value s w.angle - quadratic s w.angle z.angle) := by
  unfold residual linearCoef quadraticCoef signal centered variance dx dt linearTime quadratic
  have ode := equation s h
  push_cast at ode ⊢
  linear_combination decay s z.clock * ((w.clock:ℂ)-z.clock) * ode

theorem residual_bound {s : ℂ} (line : s.re = 1) {z w : State} (le : 0 ≤ dt z w)
    (seg : uIcc z.angle w.angle ⊆ Ioo (0:ℝ) (2*π)) {A C : ℝ} (cp : 0 ≤ C)
    (a : ∀ t ∈ uIcc z.angle w.angle, ‖first s t‖ ≤ A)
    (c : ∀ t ∈ uIcc z.angle w.angle, ‖third s t‖ ≤ C) :
    ‖residual s z w‖ ≤ ‖s‖^2 * dt z w ^ 2 +
      ‖s‖ * dt z w * (A * |dx z w|) + C * |dx z w|^3 := by
  have clock := sub_nonneg.mp le
  have v := value_norm (s := s) (by linarith) z.range
  rw [cancel s (seg left_mem_uIcc)]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · apply (norm_add_le _ _).trans
    apply add_le_add
    · rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) v).trans (time_error line z.elapsed clock)
    · rw [norm_mul]
      exact mul_le_mul (decay_lipschitz line z.elapsed clock)
        (value_error s seg a) (norm_nonneg _) (mul_nonneg (norm_nonneg _) le)
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (decay_le line z.elapsed)).trans
      (quadratic_error s cp seg c)

theorem reflecting_bound {s : ℂ} (line : s.re = 1) {z w : State} (le : 0 ≤ dt z w)
    (x : z.angle ≤ π) (y : w.angle ≤ π) :
    ‖signal s w - signal s z‖ ≤ ‖s‖ * (dt z w + w.angle^2 + z.angle^2) := by
  have lo : 0 ≤ s.re := by linarith
  have v := value_norm lo w.range (s := s)
  have f := (norm_sub_le_norm_sub_add_norm_sub (value s w.angle) (transform s)
    (value s z.angle))
  rw [norm_sub_rev (transform s)] at f
  have err := f.trans (add_le_add (near_zero lo ⟨w.range.1,y⟩) (near_zero lo ⟨z.range.1,x⟩))
  have eq : signal s w - signal s z =
      (decay s w.clock - decay s z.clock)*value s w.angle +
      decay s z.clock * (value s w.angle - value s z.angle) := by unfold signal;ring
  rw [eq]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul]
  have p := (mul_le_of_le_one_right (norm_nonneg (decay s w.clock - decay s z.clock)) v).trans
    (decay_lipschitz line z.elapsed (sub_nonneg.mp le))
  have q := (mul_le_of_le_one_left (norm_nonneg (value s w.angle - value s z.angle))
    (decay_le line z.elapsed)).trans err
  unfold dt
  linarith only [p,q]

end
end KiwiLean.R398.Arm.Transform.Stop
