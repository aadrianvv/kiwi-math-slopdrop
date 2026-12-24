import KiwiLean.S0005.AxisNorms

/-! S0005. Ordinary monomials, their degrees, and the inputs for
the time-integration argument in the scalar problem. -/
noncomputable section
namespace KiwiLean.S0005.Axis
open MeasureTheory Set
set_option autoImplicit false

abbrev Factor := Test × Mode
def mass (I : List Factor) : ℕ := (I.map (fun i => i.2.p+1)).sum
def deg (a : Mode) (I : List Factor) : ℕ := a.p + mass I

variable {Ω : Type*}

def Data.occ (o : Data Ω) : Test → Mode → Ω → ℂ
  | .one => o.U
  | .axis => o.V
  | .belt => o.W

def Jet.prod (o : Data Ω) (I : List Factor) (ω : Ω) : ℂ :=
  (I.map (fun i => o.occ i.1 i.2 ω)).prod

def Data.raw (o : Data Ω) (t : Test) (a : Mode) (I : List Factor) (ω : Ω) : ℂ :=
  o.endpoint t a ω * Jet.prod o I ω

def Data.B (o : Data Ω) (d : ℕ) (i : Mode) (ω : Ω) : ℂ := o.A i.up ω - o.D d i ω

def Data.atTime (r x : ℝ → Ω → ℝ) (s : ℝ) : Data Ω where
  R := r s
  x := x s
  U i ω := ∫ t in Icc (0:ℝ) s, (r t ω:ℂ)^i.p * wave i.k (x t ω)
  V i ω := ∫ t in Icc (0:ℝ) s, (x t ω:ℂ) * ((r t ω:ℂ)^i.p * wave i.k (x t ω))
  W i ω := ∫ t in Icc (0:ℝ) s, (weight (x t ω):ℂ) * ((r t ω:ℂ)^i.p * wave i.k (x t ω))

open Data

theorem Data.atTime_one (r x : ℝ → Ω → ℝ) : atTime r x 1 = path r x := rfl

theorem Data.occ_time (r x : ℝ → Ω → ℝ) (t : Test) (a : Mode) (s : ℝ) (ω : Ω) :
    (atTime r x s).occ t a ω = ∫ u in Icc (0:ℝ) s, (atTime r x u).endpoint t a ω := by
  cases t with
  | one => simp only [endpoint_one]; rfl
  | axis => rfl
  | belt => rfl

theorem Data.endpoint_mul (o : Data Ω) (t : Test) (a i : Mode) (ω : Ω) :
    o.A i ω * o.endpoint t a ω = o.endpoint t (i.plus a) ω := by
  rw [endpoint,endpoint,←o.A_mul,mul_left_comm]

variable [MeasurableSpace Ω]

/-- Joint scaling of endpoint and ordinary occupation factors,
with integrability on the product of time and sample space. -/
structure Scaled (μ : Measure Ω) (r x : ℝ → Ω → ℝ) : Prop
    extends Regular μ (path r x) where
  nonzero : ∀ᵐ ω ∂μ, r 1 ω ≠ 0
  raw_mem : ∀ (t : Test) (a : Mode) (I : List Factor) {s : ℝ}, s ∈ Icc (0:ℝ) 1 →
    MemLp ((atTime r x s).raw t a I) 2 μ
  raw_prod : ∀ (t : Test) (a : Mode) (I : List Factor),
    MemLp (fun p : ℝ × Ω => (atTime r x p.1).raw t a I p.2) 2
      ((volume.restrict (Icc (0:ℝ) 1)).prod μ)
  scale : ∀ (t : Test) (a : Mode) (I : List Factor) (s : ℝ), 0 < s → s ≤ 1 →
    (∫ ω, (atTime r x s).raw t a I ω ∂μ) =
      (s:ℂ)^deg a I * ∫ ω, (path r x).raw t a I ω ∂μ

/-- Weak martingale identity for the compensated radial lift.
Only occupation products evaluated at time s are used as tests. -/
structure Compensated (μ : Measure Ω) (r x : ℝ → Ω → ℝ) (d : ℕ) : Prop where
  mean : ∀ i, (∫ ω, (path r x).B d i ω ∂μ) = 0
  raw : ∀ (i : Mode) (t : Test) (a : Mode) (I : List Factor) {s : ℝ}, s ∈ Ioc (0:ℝ) 1 →
    (∫ ω, (path r x).B d i ω * (atTime r x s).raw t a I ω ∂μ) =
      ∫ ω, (atTime r x s).B d i ω * (atTime r x s).raw t a I ω ∂μ

#print axioms Data.occ_time
end KiwiLean.S0005.Axis
