import KiwiLean.R398.ArmDomain
import KiwiLean.R404.TriangularDyadicDecomposition
import KiwiLean.R404.GridDifferences

/-! Literal finite-difference estimate on the actual Bernoulli lattice.
This declaration imports neither the continuum scaling law nor its proof. -/
noncomputable section
namespace KiwiLean.R404.Triangular
open Real Set Filter MeasureTheory
open KiwiLean.R398.Arm
open scoped ENNReal Topology

def UniformLocalUpper (Λ:ℝ) (j:ℕ) (u:ℝ):Prop:=
  ∃B:ℝ,0≤B ∧ ∀ᶠ R:ℝ in atTop,∀p:Icc (0:ℝ) 1,
    |(p:ℝ)-(critical:ℝ)|≤Λ*R^(-(3/4:ℝ)) → ∀n:ℕ, ⌊R^volumeExponent*u⌋₊≤n →
    R^(armExponent+volumeExponent*(1+(j:ℝ)))*|diff j (fullVolumeMass p) n|≤B

end KiwiLean.R404.Triangular
end
