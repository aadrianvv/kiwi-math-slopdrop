import KiwiLean.S0005.ModeRecovery
import Mathlib.Analysis.Complex.Trigonometric

/-! S0005, scalar companion. In dimension d use a single coordinate
x of the unit direction. Frequencies are integers times x itself,
so neither differentiation nor the observable has a pole at ±1. -/
noncomputable section
namespace KiwiLean.S0005.Axis
open MeasureTheory Set
set_option autoImplicit false

def wave (k : ℤ) (x : ℝ) : ℂ := Complex.exp ((k:ℂ)*x*Complex.I)
def weight (x : ℝ) : ℝ := 1 - x^2

@[simp] theorem wave_zero (x : ℝ) : wave 0 x = 1 := by simp [wave]
@[simp] theorem wave_norm (k : ℤ) (x : ℝ) : ‖wave k x‖ = 1 := by
  simp [wave,Complex.norm_exp]
theorem wave_add (k l : ℤ) (x : ℝ) : wave (k+l) x = wave k x * wave l x := by
  simp [wave,add_mul,Complex.exp_add]
theorem wave_neg (k : ℤ) (x : ℝ) : wave (-k) x = star (wave k x) := by
  simp [wave,←Complex.exp_conj]

theorem weight_bound {x : ℝ} (hx : |x| ≤ 1) : |weight x| ≤ 1 := by
  have b := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [sq_abs] at b
  rw [weight,abs_le]
  constructor <;> nlinarith [sq_nonneg x]

/-- The angular functions used in the three families of integrals. -/
inductive Test where
  | one | axis | belt
  deriving DecidableEq

def Test.eval : Test → ℝ → ℝ
  | .one, _ => 1
  | .axis, x => x
  | .belt, x => weight x

theorem Test.bound (t : Test) {x : ℝ} (hx : |x| ≤ 1) : |t.eval x| ≤ 1 := by
  cases t with
  | one => simp [eval]
  | axis => exact hx
  | belt => exact weight_bound hx

def order (i : Mode) : ℝ := 2*i.p+2

/-- Coefficients of the half-Laplacian on a homogeneous radial lift. -/
def lap (d : ℕ) (i : Mode) (u v w : ℂ) : ℂ :=
  ((order i * (2*(i.p:ℝ)+d):ℝ) * u -
    (((d:ℝ)-1)*i.k:ℝ) * Complex.I * v - ((i.k:ℝ)^2:ℝ) * w) / 2

def grad (i j : Mode) (u w : ℂ) : ℂ :=
  (order i * order j : ℝ) * u - ((i.k:ℝ)*j.k:ℝ) * w

def mixed (i j : Mode) (u w : ℂ) := grad i j u w / j.scale

def link (i j : Mode) (u w : ℂ) := grad i j u w / (i.scale*j.scale:ℂ)

/-- R is the squared radius and x the scalar coordinate. U, V, W
are the occupation integrals with angular factors 1, x, and 1−x². -/
structure Data (Ω : Type*) where
  R : Ω → ℝ
  x : Ω → ℝ
  U : Mode → Ω → ℂ
  V : Mode → Ω → ℂ
  W : Mode → Ω → ℂ

namespace Data
variable {Ω : Type*}

def path (r x : ℝ → Ω → ℝ) : Data Ω where
  R := r 1
  x := x 1
  U i ω := ∫ t in Icc (0:ℝ) 1, (r t ω:ℂ)^i.p * wave i.k (x t ω)
  V i ω := ∫ t in Icc (0:ℝ) 1, (x t ω:ℂ) * ((r t ω:ℂ)^i.p * wave i.k (x t ω))
  W i ω := ∫ t in Icc (0:ℝ) 1, (weight (x t ω):ℂ) * ((r t ω:ℂ)^i.p * wave i.k (x t ω))

variable (o : Data Ω)

def A (i : Mode) (ω : Ω) : ℂ := (o.R ω : ℂ)^i.p * wave i.k (o.x ω)
def endpoint (t : Test) (i : Mode) (ω : Ω) : ℂ := (t.eval (o.x ω):ℂ) * o.A i ω
def D (d : ℕ) (i : Mode) (ω : Ω) : ℂ := lap d i (o.U i ω) (o.V i ω) (o.W i ω)
def M (d : ℕ) (i : Mode) (ω : Ω) : ℂ := (o.A i.up ω - o.D d i ω) / i.scale
def bracket (i j : Mode) (ω : Ω) : ℂ :=
  link i j (o.U (i.join j) ω) (o.W (i.join j) ω)
def residual (d : ℕ) (i j : Mode) (ω : Ω) : ℂ :=
  o.M d i ω * o.M d j ω - o.bracket i j ω

@[simp] theorem endpoint_one (i : Mode) (ω : Ω) : o.endpoint .one i ω = o.A i ω := by
  simp [endpoint,Test.eval]
@[simp] theorem A_unit (ω : Ω) : o.A Mode.unit ω = 1 := by simp [A,Mode.unit]
theorem A_bar (i : Mode) (ω : Ω) : o.A i.bar ω = star (o.A i ω) := by
  simp [A,Mode.bar,wave_neg]

theorem A_mul (i j : Mode) (ω : Ω) : o.A i ω * o.A j ω = o.A (i.plus j) ω := by
  simp only [A,Mode.plus,wave_add,pow_add]
  ring

variable [MeasurableSpace Ω] (μ : Measure Ω) (d : ℕ)
def mean (t : Test) (a : Mode) := ∫ ω, o.endpoint t a ω ∂μ
def first (t : Test) (a i : Mode) := ∫ ω, o.endpoint t a ω * o.M d i ω ∂μ
def second (t : Test) (a i j : Mode) :=
  ∫ ω, o.endpoint t a ω * o.M d i ω * o.M d j ω ∂μ
def pair (i j k l : Mode) := ∫ ω, o.residual d i j ω * o.residual d k l ω ∂μ
def linkTerm (i j k l : Mode) :=
  link i k (o.second μ d .one (i.join k) j l) (o.second μ d .belt (i.join k) j l)

end Data

variable {Ω : Type*} [MeasurableSpace Ω]

structure Regular (μ : Measure Ω) (o : Data Ω) : Prop where
  radius : ∀ᵐ ω ∂μ, 0 ≤ o.R ω
  axis : ∀ᵐ ω ∂μ, |o.x ω| ≤ 1
  conjU : ∀ i, ∀ᵐ ω ∂μ, o.U i.bar ω = star (o.U i ω)
  conjV : ∀ i, ∀ᵐ ω ∂μ, o.V i.bar ω = star (o.V i ω)
  conjW : ∀ i, ∀ᵐ ω ∂μ, o.W i.bar ω = star (o.W i ω)
  terminal : ∀ t i, MemLp (o.endpoint t i) 4 μ
  occU : ∀ i, MemLp (o.U i) 4 μ
  occV : ∀ i, MemLp (o.V i) 4 μ
  occW : ∀ i, MemLp (o.W i) 4 μ

structure Moments (μ : Measure Ω) (o : Data Ω) (d : ℕ) : Prop extends Regular μ o where
  base : ∀ i j : Mode,
    (i.p + j.p + 2 : ℂ) * o.second μ d .one Mode.unit i j =
      link i j (o.mean μ .one (i.join j)) (o.mean μ .belt (i.join j))
  two : ∀ a i j : Mode,
    (a.p + i.p + j.p + 3 : ℂ) * o.second μ d .one a.up i j =
      lap d a (o.second μ d .one a i j) (o.second μ d .axis a i j) (o.second μ d .belt a i j) +
      mixed a i (o.first μ d .one (a.join i) j) (o.first μ d .belt (a.join i) j) +
      mixed a j (o.first μ d .one (a.join j) i) (o.first μ d .belt (a.join j) i) +
      link i j (o.mean μ .one (a.up.plus (i.join j))) (o.mean μ .belt (a.up.plus (i.join j)))
  four : ∀ i j k l : Mode,
    (i.p + j.p + k.p + l.p + 4 : ℂ) * o.pair μ d i j k l =
      o.linkTerm μ d i j k l + o.linkTerm μ d i j l k +
      o.linkTerm μ d j i k l + o.linkTerm μ d j i l k

#print axioms wave_neg
#print axioms Moments
end KiwiLean.S0005.Axis
