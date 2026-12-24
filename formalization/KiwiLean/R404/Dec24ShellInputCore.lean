import KiwiLean.R404.Dec24SpatialPathCore
import KiwiLean.R404.GridDifferences

/-! The exact shell estimate interfaces, with no spatial convergence theorem in the dependency cone. -/
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology
namespace KiwiLean.R404.Triangular
def shellVolumePower (j : ℕ) : ℝ := armExponent+volumeExponent*(1+(j:ℝ))

/-- The two Fourier estimates used at the canonical parameters ±1.
The finite shells have the full power envelope for every D; the
terminal shell only has the unweighted estimate. -/
def ReferenceFourierInputs : Prop :=
  ∀ s : ℝ, s = 1 ∨ s = -1 → ∀ (j : ℕ) (D : ℝ), 0 ≤ D →
    ∃ C U : ℝ, 0 ≤ C ∧ 0 ≤ U ∧
    ∀ᶠ T : ℝ in atTop, ∀ N : ℕ, (2:ℝ)^N ≤ T → T < (2:ℝ)^(N+1) →
    ∀ n : ℕ, 2 ≤ n →
      (∀ k < N,
        |diff j (shellMass (nearCriticalProbability s T) ((2:ℝ)^k)) n| ≤
          C * ((2:ℝ)^k)^(-shellVolumePower j) *
            min 1 ((((2:ℝ)^k)^volumeExponent/(n:ℝ))^D)) ∧
      |diff j (lastShellMass (nearCriticalProbability s T) ((2:ℝ)^N)) n| ≤
        U * ((2:ℝ)^N)^(-shellVolumePower j)

/-- The two Fourier inputs of §5, stated for actual shell probabilities.
The terminal estimate intentionally does not assume the small-shell power
cutoff. Constants may depend on the path and derivative order. -/
def HasWindowShellEstimates {lam : ℝ} (P : NearCriticalSpatialPath lam) : Prop :=
  ∀ j : ℕ, ∃ D C Ctop : ℝ, 0 ≤ D ∧ 0 ≤ C ∧ 0 ≤ Ctop ∧
    0 < volumeExponent*D-(armExponent+volumeExponent*(1+(j:ℝ))) ∧
    ∀ᶠ R : ℝ in atTop, ∀ N : ℕ, (2:ℝ)^N ≤ R → R < (2:ℝ)^(N+1) →
    ∀ n : ℕ, 2 ≤ n →
      (∀ k < N,
        |diff j (shellMass (P.p R) ((2:ℝ)^k)) n| ≤
          C * ((2:ℝ)^k)^(-(armExponent+volumeExponent*(1+(j:ℝ)))) *
            min 1 ((((2:ℝ)^k)^volumeExponent/(n:ℝ))^D)) ∧
      |diff j (lastShellMass (P.p R) ((2:ℝ)^N)) n| ≤
        Ctop * ((2:ℝ)^N)^(-(armExponent+volumeExponent*(1+(j:ℝ))))


end KiwiLean.R404.Triangular
end
