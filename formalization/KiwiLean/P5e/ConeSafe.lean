import KiwiLean.P5e.ConePrice
import Mathlib.Topology.MetricSpace.Thickening

/-! Compact internal safe sets: one deterministic clip radius works for
all safe states, and a compact lower target stays away from both faces. -/
namespace KiwiLean.P5e.Wedge
open MeasureTheory Metric Real
noncomputable section

theorem v_formula {z : ℂ} (hz : z ≠ 0) :
    v z = exp (log ‖z‖ * p) * cos (arccos (z.re / ‖z‖) * p) := by
  have he : arccos (z.re / ‖z‖) = |z.arg| := by
    rw [← Complex.cos_arg hz,← Real.cos_abs,arccos_cos (abs_nonneg _) (Complex.abs_arg_le_pi _)]
  rw [he,show |z.arg| * p = |z.arg * p| by rw [abs_mul,abs_of_pos p_pos],Real.cos_abs]
  unfold v root
  rw [Complex.cpow_def_of_ne_zero hz,Complex.exp_re,Complex.mul_im,Complex.mul_re,
    Complex.ofReal_im,Complex.ofReal_re,Complex.log_im,Complex.log_re,mul_zero,
    sub_zero,mul_zero,zero_add]

theorem v_cont : Continuous v := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z = 0
  · subst z
    exact Complex.continuous_re.continuousAt.comp (Complex.continuousAt_cpow_const_of_re_pos
      (Or.inl le_rfl) p_pos)
  have he : ContinuousAt (fun w : ℂ ↦ exp (log ‖w‖ * p) * cos (arccos (w.re / ‖w‖) * p)) z := by
    have hu := norm_ne_zero_iff.mpr hz
    fun_prop (disch := assumption)
  exact he.congr (Filter.EventuallyEq.symm
    (Filter.Eventually.mono (eventually_ne_nhds hz) fun _ hh ↦ v_formula hh))

def interior := {z : ℂ | 0 < margin z ∧ ‖z‖ < 1}
def core (ε : ℝ) := {z : ℂ | ε ≤ v z ∧ ‖z‖ ≤ 1/2}
def landing := {z : ℂ | 1/32 ≤ v z ∧ ‖z‖ ≤ 1}

theorem core_compact (ε : ℝ) : IsCompact (core ε) := by
  have hh : core ε = {z | ε ≤ v z} ∩ closedBall (0:ℂ) (1/2) := by
    ext z
    simp [core,mem_closedBall]
  rw [hh]
  exact (isCompact_closedBall _ _).inter_left (isClosed_le continuous_const v_cont)

theorem landing_compact : IsCompact landing := by
  have hh : landing = {z | 1/32 ≤ v z} ∩ closedBall (0:ℂ) 1 := by
    ext z
    simp [landing,mem_closedBall]
  rw [hh]
  exact (isCompact_closedBall _ _).inter_left (isClosed_le continuous_const v_cont)

theorem safe_radius {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ z ∈ core ε, closedBall z δ ⊆ interior := by
  have hi : IsOpen interior :=
    (isOpen_lt continuous_const (show Continuous margin from by unfold margin; fun_prop)).inter
      (isOpen_lt continuous_norm continuous_const)
  have hs : core ε ⊆ interior := fun z hz ↦
    ⟨(v_pos z).mp (he.trans_le hz.1),hz.2.trans_lt (by norm_num)⟩
  obtain ⟨δ,hd,hδ⟩ := (core_compact ε).exists_cthickening_subset_open hi hs
  exact ⟨δ,hd,fun _ hz ↦ (closedBall_subset_cthickening hz δ).trans hδ⟩

#print axioms safe_radius
end
end KiwiLean.P5e.Wedge