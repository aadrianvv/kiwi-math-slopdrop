import KiwiLean.S0005.ModeMoments
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Constructions.Projective

/-! # The standard planar Brownian law and raw occupation observables

Time outside [0,1] plays no part in the increment conditions. Independence
is imposed against the full past, represented by the stopped sample path.
-/
noncomputable section
namespace KiwiLean.S0005
open Set ProbabilityTheory MeasureTheory
set_option autoImplicit false

variable {Ω : Type*} [MeasurableSpace Ω]

def Observations.atTime (W : ℝ → Ω → ℂ) (t : ℝ) : Observations Ω :=
  ⟨W t, fun i ω => ∫ s in Icc (0:ℝ) t, i.H (W s ω)⟩

def Observations.raw (o : Observations Ω) (a : Mode) (I : List Mode) (ω : Ω) : ℂ :=
  o.A a ω * (I.map (fun i => o.U i ω)).prod

def Mode.deg (a : Mode) (I : List Mode) : ℕ := a.p + (I.map (fun i => i.p+1)).sum

def history (W : ℝ → Ω → ℂ) (s : ℝ) (ω : Ω) (r : ℝ) := W (max 0 (min s r)) ω

def normalPair : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)
def planeStep (t : ℝ) (p : ℝ × ℝ) : ℂ :=
  (Real.sqrt t:ℂ) * ((p.1:ℂ) + (p.2:ℂ)*Complex.I)
def planeNormal (t : ℝ) : Measure ℂ := normalPair.map (planeStep t)

instance : IsProbabilityMeasure normalPair := by unfold normalPair; infer_instance

instance (t : ℝ) : IsProbabilityMeasure (planeNormal t) := by
  constructor
  rw [planeNormal,Measure.map_apply (by unfold planeStep; fun_prop) MeasurableSet.univ,
    preimage_univ,measure_univ]

structure Brownian (μ : Measure Ω) (W : ℝ → Ω → ℂ) : Prop where
  measurable : Measurable (Function.uncurry W)
  continuous : ∀ᵐ ω ∂μ, ContinuousOn (fun s => W s ω) (Icc (0:ℝ) 1)
  start : ∀ᵐ ω ∂μ, W 0 ω = 0
  indep : ∀ {s t : ℝ}, 0 ≤ s → s < t → t ≤ 1 →
    IndepFun (history W s) (W t - W s) μ
  increment : ∀ {s t : ℝ}, 0 ≤ s → s < t → t ≤ 1 →
    HasLaw (W t - W s) (planeNormal (t-s)) μ

#print axioms Brownian
end KiwiLean.S0005
