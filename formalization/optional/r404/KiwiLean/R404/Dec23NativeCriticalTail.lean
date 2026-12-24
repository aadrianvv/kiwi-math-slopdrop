import KiwiLean.R404.Dec23DirectCriticalTail
import KiwiLean.R398.SharpOneArm

/-! Composition with the pinned, already formalized R398 disk prefactor.
This optional file is not a request to assume the sharp disk exponent as an axiom. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real KiwiLean.R398.Arm

theorem critical_finite_cluster_volume_tail_two_sided :
    ∃ b B:ℝ,0<b ∧ 0<B ∧ ∀ᶠ n:ℕ in atTop,
      b*(n:ℝ)^(-(5/91:ℝ))≤finiteClusterVolumeTail critical n ∧
      finiteClusterVolumeTail critical n≤B*(n:ℝ)^(-(5/91:ℝ)):=by
  obtain ⟨η,c,d,hη,hc,_,_,one,_⟩:=KiwiLean.R398.sharpOneArm
  exact critical_finite_tail_two_sided_from_disk hc (one.limit (lt_min hη zero_lt_one))

#print axioms critical_finite_cluster_volume_tail_two_sided
end KiwiLean.R404.Triangular.RecordCross
end
