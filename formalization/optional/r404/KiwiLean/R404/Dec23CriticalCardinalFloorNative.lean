import KiwiLean.R404.Dec23CriticalCardinalFloor
import KiwiLean.R398.SharpOneArm

/-! Source-only adapter until replayed on the pinned optional sharp-arm package. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Filter Set KiwiLean.R398.Arm
theorem critical_cardinality_pointwise_floor :
    ∃ b:ℝ,0<b ∧ ∀ᶠ n:ℕ in atTop,b*(n:ℝ)^(-(96/91:ℝ))≤fullVolumeMass critical n := by
  obtain ⟨η,c,d,hη,hc,_,_,one,_⟩:=KiwiLean.R398.sharpOneArm
  exact critical_cardinality_pointwise_floor_from_disk hc (one.limit (lt_min hη zero_lt_one))
#print axioms critical_cardinality_pointwise_floor
end KiwiLean.R404.Triangular.RecordCross
end
