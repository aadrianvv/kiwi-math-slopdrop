import KiwiLean.S0003.NewtonComparison
import KiwiLean.S0003.GreenRecovery
import KiwiLean.S0003.GreenTarget

/-! The Green input in the avoidance theorem from pointwise kernel
bounds, the weak Green equation and the equilibrium charge on the
target. Each local measure is a finite-energy Newtonian test law. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003.Green
open Real MeasureTheory Arrangement Rayleigh
open scoped ENNReal

variable {ι F Y M : Type*} [Fintype ι] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [PseudoMetricSpace M]
    {Q : Form F} {K : Submodule ℝ F} {d : ℕ} {κ C H J r : ℝ} {D : F →ₗ[ℝ] Y}
    {sets : ι → Set (Space d)} {b : ι → ℝ} {kernel : M → M → ℝ}

structure Geometry (sets : ι → Set (Space d)) (b : ι → ℝ) (kernel : M → M → ℝ)
    (κ H R : ℝ) where
  chart : ι → Space d → M
  A : ℝ
  dim : 3 ≤ d
  unit : 0 < κ
  radius : 0 < R
  small : R ≤ 1
  nonneg : 0 ≤ A
  scale : A*R ≤ 1
  diag : loss (d-2) * A ≤ H
  off : A * (1+2^(d-2)) ≤ H
  positive : ∀ i, 0 < b i
  cap : ∀ i, Newton.capacity (sets i) = ENNReal.ofReal (b i)
  meas : ∀ i, Measurable (transported kernel chart i i)
  near : ∀ x y, 0 < dist x y → dist x y ≤ R →
    |kernel x y * (κ*dist x y^(d-2)) - 1| ≤ A * dist x y
  far : ∀ x y, 0 < dist x y → |kernel x y| ≤ A*(1+1/dist x y^(d-2))
  localChart : ∀ i, ∀ x ∈ sets i, ∀ y ∈ sets i, 0 < dist x y →
    let a := dist (chart i x) (chart i y)
    0 < a ∧ a ≤ R ∧ |dist x y / a - 1| ≤ A*R
  apart : ∀ i j, i ≠ j → ∀ x ∈ sets i, ∀ y ∈ sets j, R/2 ≤ dist (chart i x) (chart j y)

def realized (geo : Geometry sets b kernel κ H (outerRadius J r))
    (h : Ground Q K) (fl : Flow h) {path : ℝ → ℝ} (obs : Observation fl path C)
    (e : Equilibrium Q K) (cp : 0 < capacity Q K)
    (P : Potentials e.trace D (matrix (Newton.trials sets) (transported kernel geo.chart)))
    (representation : ∃ s w, e.charge = capacity Q K • P.law s w) :
    Killed F (fun i => κ*b i) (d-2) Q.V Q.g C H J r where
  Q := Q
  K := K
  ground := h
  flow := fl
  path := path
  observation := obs
  volume := rfl
  gap := rfl
  equilibrium := e
  cap := cp
  Ω := fun i => Newton.Trial (sets i)
  G := matrix (Newton.trials sets) (transported kernel geo.chart)
  test := P.test
  recover := Potentials.recover e P cp representation
  comp := Newton.chart_comparison geo.dim geo.chart geo.unit geo.radius geo.small
    geo.nonneg geo.scale geo.diag geo.off geo.positive geo.cap geo.meas geo.near geo.far
    geo.localChart geo.apart

#print axioms realized
end KiwiLean.S0003.Green
