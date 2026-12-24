import KiwiLean.P5e.ConeSteer

/-! Scale-uniform deterministic error budget for a cone insertion.
R here is the full spatial scale DR of the insertion argument. -/
namespace KiwiLean.P5e.Squash
open Metric Set
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {x y z v : E} {R η : ℝ}

theorem scale_error (hr : 0 < R) (hx : ‖x - R • y‖ ≤ R*η) :
    R⁻¹ • x ∈ closedBall y η := by
  rw [mem_closedBall,dist_eq_norm,show R⁻¹ • x - y = R⁻¹ • (x-R • y) by
    rw [smul_sub,inv_smul_smul₀ hr.ne'],norm_smul,Real.norm_of_nonneg (by positivity),
    inv_mul_le_iff₀ hr]
  exact hx

variable (h : Pointed K)
include h

theorem Pointed.robust {x' y' z' : E}
    (hi : closedBall v (4*η) ⊆ K) (ho : closedBall z (2*η) ⊆ Kᶜ)
    (hy : y + z = v) (hx : x - z = v) (hr : 0 < R) (hv : ‖v‖ ≤ R*η)
    (h₁ : ‖x' - R • x‖ ≤ R*η) (h₂ : ‖y' - R • y‖ ≤ R*η)
    (h₃ : ‖z' - R • z‖ ≤ 2*(R*η)) :
    z' ∉ K ∧ y' + z' ∈ K ∧ x' - z' - v ∈ K := by
  have he {w : E} (hw : ‖w - R • v‖ ≤ R*(4*η)) : w ∈ K := by
    have hh := h.smul R hr.le _ (hi (scale_error hr hw))
    rwa [smul_inv_smul₀ hr.ne'] at hh
  refine ⟨?_,he ?_,he ?_⟩
  · intro hm
    exact ho (scale_error hr (show ‖z' - R • z‖ ≤ R*(2*η) by linarith only [h₃]))
      (h.smul R⁻¹ (by positivity) z' hm)
  · rw [← hy,smul_add,show y' + z' - (R • y + R • z) =
        (y' - R • y) + (z' - R • z) by abel]
    exact (norm_add_le _ _).trans ((add_le_add h₂ h₃).trans
      (by linarith only [hv,norm_nonneg v]))
  · rw [show x' - z' - v - R • v = (x' - R • x) - (z' - R • z) - v by
      conv_lhs => rhs; rw [← hx,smul_sub]
      abel]
    refine (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans
      (add_le_add h₁ h₃)) hv).trans_eq ?_)
    ring

theorem Pointed.tolerance (hv : v ∈ interior K) (hz : z ∉ K) :
    ∃ η > 0, closedBall v (4*η) ⊆ K ∧ closedBall z (2*η) ⊆ Kᶜ := by
  obtain ⟨a,ha,ha'⟩ := nhds_basis_closedBall.mem_iff.mp
    (mem_interior_iff_mem_nhds.mp hv)
  obtain ⟨b,hb,hb'⟩ := nhds_basis_closedBall.mem_iff.mp
    (h.closed.isOpen_compl.mem_nhds hz)
  refine ⟨min (a/4) (b/2),by positivity,(closedBall_subset_closedBall ?_).trans ha',
    (closedBall_subset_closedBall ?_).trans hb'⟩
  · linarith only [min_le_left (a/4) (b/2)]
  · linarith only [min_le_right (a/4) (b/2)]

#print axioms Pointed.robust
#print axioms Pointed.tolerance
end
end KiwiLean.P5e.Squash