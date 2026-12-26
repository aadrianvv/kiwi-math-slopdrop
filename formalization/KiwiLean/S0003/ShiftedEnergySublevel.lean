import KiwiLean.S0003.ClosedEpigraphMinimizer
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic
/-! Genuine L²-proximal minimization on a closed energy epigraph. Only
simultaneously bounded norm and energy are required to be compact. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set
variable {H : Type*} [NormedAddCommGroup H]

theorem shifted_subgraph_compact (G B : Set (H × ℝ)) (gb : B ⊆ G) (closed : IsClosed B)
    (nn : ∀ (u : H) (s : ℝ), (u,s)∈G → 0≤s)
    (comp : ∀ a:ℝ, 0≤a → IsCompact (closure {u:H | ‖u‖≤a ∧ ∃s≤a,(u,s)∈G})) (f : H) :
    IsCompact (B ∩ {x : H×ℝ | x.2+‖x.1-f‖^2≤‖f‖^2}) := by
  let d : H × ℝ → ℝ := fun x => x.2+‖x.1-f‖^2
  have cd : Continuous d := continuous_snd.add ((continuous_fst.sub continuous_const).norm.pow 2)
  let a := ‖f‖^2
  let k := a+2*‖f‖+1
  have an : 0≤a := sq_nonneg _
  have kn : 0≤k := by dsimp [k];positivity
  have ak : a≤k := by dsimp [k];linarith [norm_nonneg f]
  let T := closure {u:H | ‖u‖≤k ∧ ∃s≤k,(u,s)∈G}
  let S := B ∩ {x | d x≤a}
  have SC : IsClosed S := closed.inter (isClosed_le cd continuous_const)
  have ST : S ⊆ T ×ˢ Icc 0 a := by
    intro w hw
    have ep := nn w.1 w.2 (gb hw.1)
    have price : w.2+‖w.1-f‖^2≤a := hw.2
    have wa : w.2≤a := by linarith [sq_nonneg ‖w.1-f‖]
    have df : ‖w.1-f‖≤‖f‖ := by
      apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      exact (le_add_of_nonneg_left ep).trans price
    have wn : ‖w.1‖≤2*‖f‖ := by
      have h := norm_add_le (w.1-f) f
      rw [sub_add_cancel] at h
      linarith
    have wk : ‖w.1‖≤k := by dsimp only [k];linarith
    exact ⟨subset_closure ⟨wk,w.2,wa.trans ak,gb hw.1⟩,ep,wa⟩
  exact ((comp k kn).prod isCompact_Icc).of_isClosed_subset SC ST

#print axioms shifted_subgraph_compact
end KiwiLean.S0003

