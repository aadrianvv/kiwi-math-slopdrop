import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import KiwiLean.S0047.SignedContractionDetection

/-! Exact signed contraction criterion: every nonzero Specht intertwiner into either
exchange sector is detected by a concrete pair of polytabloids and one letter map. -/
namespace KiwiLean.S0047.Contraction
noncomputable section
open OAI.Saxl
open scoped TensorProduct

private def dotEval {n d : ℕ} (x : WordSpace n d) : Module.Dual ℂ (WordSpace n d) where
  toFun := dotProduct x
  map_add' _ _ := dotProduct_add _ _ _
  map_smul' c _ := dotProduct_smul c _ _

lemma rawPair_detect {n : ℕ} {α : YoungDiagram} (a : Tableau n α)
    (z : Specht a ⊗[ℂ] Specht a) (hz : spechtTensorMap a a z ≠ 0) :
    ∃ (u v : Tableau n α), dotProduct (spechtTensorMap a a z) (rawPair u v) ≠ 0 := by
  classical
  let Z := spechtTensorMap a a z
  by_contra hn
  push Not at hn
  have H (u v : Tableau n α) : dotEval (star Z) (rawPair u v) = 0 := by
    change dotProduct (star Z) (rawPair u v) = 0
    have hr : star (rawPair u v) = rawPair u v := polytabloidTensor_real u v
    have hh : dotProduct Z (rawPair u v) = 0 := hn u v
    calc
      _ = star (dotProduct (star (rawPair u v)) Z) := Matrix.star_dotProduct _ _
      _ = star (dotProduct Z (rawPair u v)) := congrArg star ((congrArg (fun w => dotProduct w Z) hr).trans (dotProduct_comm _ _))
      _ = 0 := (congrArg star hh).trans (star_zero _)
  have e : dotEval (star Z) (spechtTensorMap a a z) = 0 := spechtTensor_linear_ext a a (dotEval (star Z)) H z
  change dotProduct (star Z) Z = 0 at e
  let : PartialOrder ℂ := RCLike.toPartialOrder
  let : StarOrderedRing ℂ := RCLike.toStarOrderedRing
  exact hz (dotProduct_star_self_eq_zero.mp e)


end
end KiwiLean.S0047.Contraction
