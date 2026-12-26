import KiwiLean.S0003.ShiftedEnergySublevel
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

theorem true_shifted_subgraph_minimum (G B : Set (H × ℝ)) (gb : B ⊆ G) (closed : IsClosed B)
    (nn : ∀ (u : H) (s : ℝ), (u,s)∈G → 0≤s) (z : ((0:H),(0:ℝ))∈B)
    (comp : ∀ a:ℝ, 0≤a → IsCompact (closure {u:H | ‖u‖≤a ∧ ∃s≤a,(u,s)∈G})) (f : H) :
    ∃ u:H, (u,closedEnergy B u)∈B ∧
      ∀v:H,(energyFiber B v).Nonempty →
        closedEnergy B u+‖u-f‖^2 ≤ closedEnergy B v+‖v-f‖^2 := by
  let d : H × ℝ → ℝ := fun x => x.2+‖x.1-f‖^2
  have cd : Continuous d := continuous_snd.add ((continuous_fst.sub continuous_const).norm.pow 2)
  let a := ‖f‖^2
  let S := B ∩ {x | d x≤a}
  have cp : IsCompact S := shifted_subgraph_compact G B gb closed nn comp f
  have non : S.Nonempty := ⟨(0,0),z,by simp [d,a]⟩
  obtain ⟨x,hx,least⟩ := cp.exists_isMinOn non cd.continuousOn
  have pos (v:H) (t:ℝ) (h:(v,t)∈B):0≤t := nn v t (gb h)
  have xu := closedEnergy_mem B closed pos x.1 ⟨x.2,hx.1⟩
  have xl : closedEnergy B x.1≤x.2 := csInf_le ⟨0,fun _ e=>pos _ _ e⟩ hx.1
  refine ⟨x.1,xu,?_⟩
  intro v hv
  let w := (v,closedEnergy B v)
  have win : w∈B := closedEnergy_mem B closed pos v hv
  have best : d x≤d w := by
    by_cases q:d w≤a
    · exact least (show w∈S from ⟨win,q⟩)
    · exact hx.2.trans (le_of_not_ge q)
  exact (add_le_add xl (le_refl (‖x.1-f‖^2))).trans best

#print axioms true_shifted_subgraph_minimum
end KiwiLean.S0003
