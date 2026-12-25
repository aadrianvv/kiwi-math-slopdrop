import KiwiLean.R007.OrdinaryCompactSoftPrice
import KiwiLean.R007.OrdinaryFamilyLimit

/-! The retained probability of all the original integer comparisons,
and its ratio to the soft-wall mass. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a.Isonormal KiwiLean.P4a
open KiwiLean.R007.BlockApprox
open scoped ENNReal Topology MeasureTheory ProbabilityTheory

def ordinaryRetainedMass {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (J : Driving →ₗᵢ[ℝ] Lp ℝ 2 P) (D η : ℝ) (m : ℕ) (M : ℝ)
    (b : ℕ → ℝ) : ℝ :=
  if h : 0 < m ∧ 0 < M ∧ (m : ℝ) ≤ M then
    let T := log ((m : ℝ)+1)
    let Q := (((P.restrict (ordinarySoftWall J T D η)).prod P).prod P).prod (permanentUniforms m)
    let F := fun z => (permanentGibbsPair J h.1 h.2.1 h.2.2 z).swap
    Q.real (F ⁻¹' ordinaryEarlyComparison m m b)
  else 0

def ordinaryRetainedPrice {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (J : Driving →ₗᵢ[ℝ] Lp ℝ 2 P) (D η : ℝ) (m : ℕ) (M : ℝ)
    (b : ℕ → ℝ) : ℝ :=
  ordinaryRetainedMass J D η m M b / softMass P J (log ((m : ℝ)+1)) D η

end KiwiLean.R007.Gaussian
