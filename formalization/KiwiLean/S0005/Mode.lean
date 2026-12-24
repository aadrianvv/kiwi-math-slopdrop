import KiwiLean.S0005.PairAverage
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! S0005. The mode (p,k) denotes the function r^(2p) exp(ikθ).
Applying Δ/2 to its radial successor multiplies this mode by λ.
The gradient pairing of two successors multiplies their joined mode
by the coefficient γ. All time integrals are ordinary occupations. -/
noncomputable section
namespace KiwiLean.S0005
open MeasureTheory
set_option autoImplicit false

structure Mode where
  p : ℕ
  k : ℤ

namespace Mode

variable (i j : Mode)

def up : Mode := ⟨i.p+1,i.k⟩
def bar : Mode := ⟨i.p,-i.k⟩
def plus : Mode := ⟨i.p+j.p,i.k+j.k⟩
def join : Mode := ⟨i.p+j.p+1,i.k+j.k⟩
def H (z : ℂ) : ℂ := harmonic (2*i.p) i.k z
def scale : ℝ := max 1 |(i.k:ℝ)|
def lap : ℝ := ((2*(i.p:ℝ)+2)^2-(i.k:ℝ)^2)/2
def grad : ℝ := (2*(i.p:ℝ)+2)*(2*(j.p:ℝ)+2)-(i.k:ℝ)*(j.k:ℝ)
def mixed : ℝ := i.grad j / j.scale
def link : ℝ := i.grad j / (i.scale*j.scale)

theorem one_le_scale : 1 ≤ i.scale := le_max_left ..
theorem scale_pos : 0 < i.scale := zero_lt_one.trans_le i.one_le_scale
theorem abs_le_scale : |(i.k:ℝ)| ≤ i.scale := le_max_right ..
@[simp] theorem scale_bar : i.bar.scale = i.scale := by simp [scale,bar]
@[simp] theorem lap_bar : i.bar.lap = i.lap := by simp [lap,bar]
@[simp] theorem bar_bar : i.bar.bar = i := by simp [bar]
@[simp] theorem bar_up : i.up.bar = i.bar.up := rfl
@[simp] theorem link_bar : i.bar.link j.bar = i.link j := by simp [link,grad,bar,scale]
@[simp] theorem join_bar : i.bar.join j.bar = (i.join j).bar := by simp [join,bar,add_comm]
theorem H_bar (z : ℂ) : i.bar.H z = star (i.H z) := (harmonic_conj ..).symm
theorem H_mul {z : ℂ} (nz : z ≠ 0) : i.H z * j.H z = (i.plus j).H z := by
  rw [H,H,harmonic_mul _ _ nz,H,plus,Nat.mul_add]
theorem H_norm {z : ℂ} (nz : z ≠ 0) : ‖i.H z‖ = ‖z‖ ^ (2*i.p) :=
  norm_harmonic _ _ nz

end Mode

/-- Terminal value and the family of time-integrated angular modes. -/
structure Observations (Ω : Type*) where
  Z : Ω → ℂ
  U : Mode → Ω → ℂ

namespace Observations
variable {Ω : Type*} (o : Observations Ω)

def path (W : ℝ → Ω → ℂ) : Observations Ω where
  Z := W 1
  U i ω := ∫ t in Set.Icc (0:ℝ) 1, i.H (W t ω)

def A (i : Mode) (ω : Ω) : ℂ := i.H (o.Z ω)

/-- Normalize the compensated observable so that its second moment
is bounded uniformly in the frequency. -/
def M (i : Mode) (ω : Ω) : ℂ :=
  (o.A i.up ω - i.lap * o.U i ω) / i.scale

def residual (i j : Mode) (ω : Ω) : ℂ :=
  o.M i ω * o.M j ω - i.link j * o.U (i.join j) ω

theorem A_bar (i : Mode) (ω : Ω) : o.A i.bar ω = star (o.A i ω) := Mode.H_bar ..

theorem path_bar (W : ℝ → Ω → ℂ) (i : Mode) (ω : Ω) :
    (path W).U i.bar ω = star ((path W).U i ω) := by
  simp only [path,Mode.H_bar,Complex.star_def,integral_conj]

end Observations
#print axioms Observations.path_bar
end KiwiLean.S0005
