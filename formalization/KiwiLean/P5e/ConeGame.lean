import KiwiLean.P5e.RotStop
import KiwiLean.P5e.ConeSafe

/-! Exact stopped prices on a finite mesh, starting at real s.
All states of the register remain in the open truncated wedge. -/
namespace KiwiLean.P5e.Wedge
open MeasureTheory Metric
noncomputable section

structure Game (s ε : ℝ) (b : ℂ) where
  pos : 0 < s
  small : s < 1
  rad : ℝ
  rad_pos : 0 < rad
  valid : ∀ z ∈ core ε, closedBall z rad ⊆ interior

namespace Game
variable {s ε : ℝ} {b : ℂ}

theorem exists_game (hs : 0 < s) (hu : s < 1) (he : 0 < ε) (b : ℂ) :
    Nonempty (Game s ε b) := by
  obtain ⟨δ,hd,hδ⟩ := safe_radius he
  exact ⟨⟨hs,hu,δ,hd,hδ⟩⟩

variable (A : Game s ε b)

def reg : Register := ⟨s,b,A.rad,A.rad_pos.le,core ε,(core_compact ε).measurableSet⟩

theorem start_mem : A.reg.start ∈ interior := by
  change 0 < margin s ∧ ‖(s:ℂ)‖ < 1
  rw [Complex.norm_of_nonneg A.pos.le]
  exact ⟨by simpa [margin] using A.pos,A.small⟩

theorem run_mem (X : Trajectory) (n : ℕ) : A.reg.run X n ∈ interior := by
  induction n with
  | zero => exact A.start_mem
  | succ n ih =>
    rw [Register.run,Register.advance]
    split
    · rename_i h
      apply A.valid _ h
      rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left]
      exact jump_le b A.rad_pos.le _
    · exact ih

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → Trajectory} {N : ℕ} {h : ℝ}
    (G : GaussianMesh h N X μ)
include G

theorem price {F : ℂ → ℂ} {M : ℝ} (hm : 0 ≤ M) (hf : Measurable F)
    (hb : ∀ {w}, ‖w‖ ≤ 1 → ‖F w‖ ≤ M)
    (hd : ∀ {w}, 0 < margin w → DifferentiableAt ℂ F w) :
    Integrable (fun ω ↦ (F (A.reg.run (X ω) N)).re) μ ∧
      (∫ ω, (F (A.reg.run (X ω) N)).re ∂μ) = (F s).re := by
  have he := A.reg.stopped_mean G (truncate_meas hf) (truncate_bound hm hb)
    fun z hz w hw ↦ truncate_diff (A.valid z hz hw).2 (hd (A.valid z hz hw).1)
  have heq : ∀ ω, truncate F (A.reg.run (X ω) N) = F (A.reg.run (X ω) N) :=
    fun ω ↦ ite_eq_left (A.run_mem (X ω) N).2.le
  simp only [heq,show truncate F A.reg.start = F s from ite_eq_left A.start_mem.2.le] at he
  have hi : Integrable (fun ω ↦ F (A.reg.run (X ω) N)) μ :=
    Integrable.of_bound (hf.comp ((A.reg.run_meas N).comp G.meas)).aestronglyMeasurable
      M (ae_of_all _ fun ω ↦ hb (A.run_mem (X ω) N).2.le)
  exact ⟨hi.re,(integral_re hi).trans (congrArg Complex.re he)⟩

theorem u_price : Integrable (fun ω ↦ u (A.reg.run (X ω) N)) μ ∧
    (∫ ω, u (A.reg.run (X ω) N) ∂μ) ≤ 2*s^p := by
  have hp := A.price G (by norm_num : (0:ℝ) ≤ 3) U_meas U_norm U_diff
  exact ⟨hp.1,hp.2.trans_le (u_start A.pos.le)⟩

theorem v_price : Integrable (fun ω ↦ v (A.reg.run (X ω) N)) μ ∧
    (∫ ω, v (A.reg.run (X ω) N) ∂μ) = s^p :=
  A.price G zero_le_one root_meas root_le root_diff

#print axioms u_price
#print axioms v_price
end Game
end
end KiwiLean.P5e.Wedge