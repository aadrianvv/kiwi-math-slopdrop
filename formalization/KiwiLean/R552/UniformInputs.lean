import KiwiLean.R552.TraceLimit
import KiwiLean.R552.Occupancy

/-!
# Separate interfaces for the three estimates in the uniform threshold argument

The graph vertex set may be fixed canonically by transport. These predicates
refer to the actual counts and the actual real matching partition functions.
-/

set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology Classical
namespace KiwiLean.R552

def LowTraceControl : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ {q d : ℕ} (G : SimpleGraph (BlockVertices q d)),
    0 < q → 2 ≤ d → G.IsRegularOfDegree d → ¬ IsBlockUnion G q d →
    ∀ x : ℝ, 1 / (12 * (d:ℝ)) ≤ x →
      (1 / (d:ℝ))^3 + Switch.errorRatio G d ≤ C * logDiscrepancy G q d x

def GrowingTransfer : Prop :=
  ∀ (q d k s : ℕ → ℕ) (G : ∀ n, SimpleGraph (BlockVertices (q n) (d n))),
    (∀ n, 0 < q n) → (∀ n, 2 ≤ d n) → (∀ n, 4 ≤ k n) →
    (∀ n, k n + s n = q n * d n) → (∀ n, q n * d n ≤ 12 * k n) →
    (∀ n, (G n).IsRegularOfDegree (d n)) →
    (∀ n, matchingCount (blockGraph (q n) (d n)) (k n) ≤ matchingCount (G n) (k n)) →
    Tendsto s atTop atTop → ∃ z : ℕ → ℝ,
      (∀ᶠ n in atTop, 1 / (12 * (d n:ℝ)) ≤ z n) ∧
      (∀ᶠ n in atTop, (d n:ℝ) / (12 * (1+(s n:ℝ))^2) ≤ z n) ∧
      Tendsto (fun n => (1+(s n:ℝ))^240 * logDiscrepancy (G n) (q n) (d n) (z n))
        atTop (𝓝 0)

def InitialRange : Prop :=
  ∀ {q d k : ℕ} (G : SimpleGraph (BlockVertices q d)),
    0 < q → 2 ≤ d → G.IsRegularOfDegree d → 12 * (k-1) ≤ q * d →
    matchingCount G k ≤ matchingCount (blockGraph q d) k ∧
      (4 ≤ k → matchingCount G k = matchingCount (blockGraph q d) k → IsBlockUnion G q d)

end KiwiLean.R552
