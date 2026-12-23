import KiwiLean.S0002.RadialPullback
import Mathlib.Analysis.Normed.Group.Seminorm
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Every continuous even radial shape whose actual gauge satisfies the
triangle inequality gives all hypotheses needed by the two physical path
comparison theorems. No smoothness or compactness at the origin is assumed. -/
namespace KiwiLean.S0002.Pullback
noncomputable section
open Real Set Metric Filter NormedSpace
open scoped NNReal Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

structure GaugePathData (F : E→ℝ) (ε : ℝ) where
  N : AddGroupNorm E
  gauge_eq : ∀x,N x=gauge F ε x
  hom : ∀r : ℝ,∀x : E,N (r•x)=|r| * N x
  continuous : Continuous (N : E→ℝ)
  K : ℝ≥0
  upper : ∀x : E,N x≤K*‖x‖
  lower : ∀x : E,‖x‖≤K*N x
  radius : ℝ
  radius_pos : 0<radius
  radius_le : ∀x : E,N x=1→ radius≤‖x‖
  unit : ∀x : E,‖x‖=1→N (radial F ε x)=1
  inverse : ∀x : E,N x=1→ radial F ε (NormedSpace.normalize x)=x

omit [FiniteDimensional ℝ E] in
theorem gauge_abs_hom (F : E→ℝ) (even : ∀x,F (-x)=F x) (ε r : ℝ) (x : E) :
    gauge F ε (r•x)=|r| * gauge F ε x := by
  rcases lt_trichotomy 0 r with h|rfl|h
  · rw [gauge_smul_pos F ε h,abs_of_pos h]
  · simp [gauge]
  · rw [gauge,gauge,norm_smul,Real.norm_eq_abs,normalize_smul_of_neg h,even];ring

omit [FiniteDimensional ℝ E] in
/-- The bundled group norm has precisely the original radial gauge as its value. -/
def radialGaugeNorm (F:E→ℝ) (even:∀x,F (-x)=F x) (ε:ℝ)
    (triangle:∀x y:E,gauge F ε (x+y)≤gauge F ε x+gauge F ε y) : AddGroupNorm E :=
  {
    toFun := gauge F ε
    map_zero' := by simp [gauge]
    add_le' := triangle
    neg' := fun x ↦ by simpa using gauge_abs_hom F even ε (-1) x
    eq_zero_of_map_eq_zero' := fun x hx ↦ by simpa [gauge] using hx }

#print axioms radialGaugeNorm
end
end KiwiLean.S0002.Pullback
