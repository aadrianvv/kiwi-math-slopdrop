import KiwiLean.R406.Pentagon
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Rotations, growth order and scaled exponential estimates for the three-ray problem. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Real
open scoped Topology ComplexConjugate

def rot (x : ℝ) : ℂ := Complex.exp ((x : ℂ) * Complex.I)
def ray (x r : ℝ) : ℂ := -(r:ℂ) * rot x

def OrderAtMost (f : ℂ → ℂ) (ρ : ℝ) : Prop :=
  ∀ c : ℝ, ρ < c → ∃ M : ℝ, 0 < M ∧ ∀ z, ‖f z‖ ≤ exp (M * (1 + ‖z‖^c))

def Upper (L : ℝ → ℝ) (f : ℝ → ℂ) (a : ℝ) : Prop :=
  ∀ b : ℝ, a < b → ∀ᶠ r in atTop, ‖f r‖ ≤ exp (b * L r)

def Lower (L : ℝ → ℝ) (f : ℝ → ℂ) (a : ℝ) : Prop :=
  ∀ b : ℝ, b < a → ∀ᶠ r in atTop, exp (b * L r) ≤ ‖f r‖

structure Rates (L : ℝ → ℝ) (f : ℝ → ℂ) (a : ℝ) : Prop where
  up : Upper L f a
  down : Lower L f a

lemma rot_add (x y : ℝ) : rot (x+y) = rot x * rot y := by
  simp only [rot,Complex.ofReal_add,add_mul,Complex.exp_add]

lemma rot_neg (x : ℝ) : rot (-x) = conj (rot x) := by
  simp [rot,←Complex.exp_conj]

@[simp] lemma rot_zero : rot 0 = 1 := by simp [rot]

@[simp] lemma norm_rot (x : ℝ) : ‖rot x‖ = 1 := by simp [rot,Complex.norm_exp]

@[simp] lemma rot_pi : rot π = -1 := Complex.exp_pi_mul_I

lemma rot_turn (x : ℝ) : rot (x+2*π) = rot x := by
  rw [two_mul,rot_add,rot_add,rot_pi,neg_mul_neg,one_mul,mul_one]

lemma ray_turn (x r : ℝ) : ray (x+2*π) r = ray x r := by rw [ray,ray,rot_turn]

lemma rot_ray (y x r : ℝ) : rot y * ray x r = ray (x+y) r := by
  rw [ray,ray,rot_add]
  ring

lemma rot2_ray (y x r : ℝ) : rot y ^ 2 * ray x r = ray (x+2*y) r := by
  rw [sq,←rot_add,←two_mul,rot_ray]

lemma ray_zero (x : ℝ) : ray x 0 = 0 := by simp [ray]

lemma norm_ray {r : ℝ} (hr : 0 ≤ r) (x : ℝ) : ‖ray x r‖ = r := by
  simp [ray,abs_of_nonneg hr]

lemma ray_continuous (x : ℝ) : Continuous (ray x) := by unfold ray; fun_prop

lemma rot_α : rot α = ω := rfl

lemma rot_nonzero (x : ℝ) : rot x ≠ 0 := Complex.exp_ne_zero _

end KiwiLean.R406
