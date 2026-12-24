import KiwiLean.R404.Dec24ShapeActualLawTightness

/-! Literal moving exact-mass lattice sequences and their deterministic
weak-law masses. Kept independent of the moment and uniqueness proof. -/
noncomputable section
namespace KiwiLean.R404.Triangular
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology BoundedContinuousFunction
attribute [local instance] shapeWeakMeasurable shapeWeakBorel

structure ShapeExactSequence (lam v : ℝ) where
  R : ℕ→ℝ
  p : ℕ→Set.Icc (0:ℝ) 1
  n : ℕ→ℕ
  positiveR : ∀ i, 0<R i
  large : Tendsto R atTop atTop
  bias : Tendsto (fun i => ((p i:ℝ)-1/2)*(R i)^(3/4:ℝ)) atTop (𝓝 lam)
  size : Tendsto (fun i => (n i:ℝ)/(R i)^volumeExponent) atTop (𝓝 v)
  positive : ∀ i, 0<fullVolumeMass (p i) (n i)

def ShapeExactSequence.law {lam v : ℝ} (s : ShapeExactSequence lam v) (i : ℕ) :
    ProbabilityMeasure (FiniteMeasure (ℝ×ℝ)) := exactShapeWeakLaw (s.p i) (s.n i) (s.R i) (s.positive i)

def ShapeExactSequence.mass {lam v : ℝ} (s : ShapeExactSequence lam v) (i : ℕ) : ℝ≥0 :=
  Real.toNNReal ((s.R i)^(-volumeExponent))*(s.n i:ℝ≥0)

theorem ShapeExactSequence.mass_coe {lam v : ℝ} (s : ShapeExactSequence lam v) (i : ℕ) :
    (s.mass i:ℝ)=(s.n i:ℝ)/(s.R i)^volumeExponent := by
  rw [ShapeExactSequence.mass,NNReal.coe_mul,Real.coe_toNNReal _ (Real.rpow_nonneg (s.positiveR i).le _),
    NNReal.coe_natCast,Real.rpow_neg (s.positiveR i).le,div_eq_inv_mul]

theorem ShapeExactSequence.mass_tendsto {lam v : ℝ} (s : ShapeExactSequence lam v) (_hv : 0≤v) :
    Tendsto s.mass atTop (𝓝 (Real.toNNReal v)) := by
  have H := continuous_real_toNNReal.tendsto v |>.comp s.size
  convert H using 1
  funext i
  change s.mass i = Real.toNNReal ((s.n i:ℝ)/(s.R i)^volumeExponent)
  rw [←s.mass_coe,Real.toNNReal_coe]

theorem ShapeExactSequence.ae_mass {lam v : ℝ} (s : ShapeExactSequence lam v) (i : ℕ) :
    ∀ᵐ μ ∂(s.law i:Measure (FiniteMeasure (ℝ×ℝ))), μ.mass=s.mass i :=
  exactShapeWeakLaw_mass (s.p i) (s.n i) (s.R i) (s.positive i)

#print axioms ShapeExactSequence.ae_mass
end KiwiLean.R404.Triangular
end
