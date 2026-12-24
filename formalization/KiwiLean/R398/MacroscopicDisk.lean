import KiwiLean.R398.ExteriorPath
import KiwiLean.R398.ExteriorLog
import KiwiLean.R398.WiredAssembly

/-! A macroscopic disk lies in every ranked finite hole-free site domain.
This is proved directly for the extremal-derivative radius by combining
the exterior path with the log-lift Bloch estimate. In particular no
extra Koebe or Riemann mapping assumption is required for the wired
attachment/rough comparison. -/

namespace KiwiLean.R398.Arm

open Filter Metric Real Set
open KiwiLean.R404.Triangular
open scoped Topology
noncomputable section

theorem interior_ball_half {U : Set Site} {x : Site} (hx : x ∈ U) :
    ball (center x) (1/2) ⊆ tileRegion U := by
  apply interior_maximal _ isOpen_ball
  intro z hz
  have ht : z ∈ tile x := by
    intro w
    by_cases hw : x=w
    · simp [hw]
    · have hfar := center_dist_ge_one hw
      have hh := dist_triangle (center x) z (center w)
      rw [dist_comm (center x) z] at hh
      linarith [mem_ball.mp hz]
  exact mem_iUnion.mpr ⟨x,mem_iUnion.mpr ⟨hx,ht⟩⟩

theorem zero_mem_tileRegion {U : Set Site} (h0 : 0 ∈ U) : 0 ∈ tileRegion U := by
  have hc : center 0 = 0 := by
    rw [← norm_eq_zero,center_norm,euclideanRadius_zero]
  apply interior_ball_half h0
  rw [hc]
  exact mem_ball_self (by norm_num)

theorem radius_le_exterior_center {U : Set Site} (hU : Domain U) {x : Site} (hx : x ∉ U) :
    radius U ≤ (256*π)*euclideanRadius x := by
  obtain ⟨R,hR⟩ := tileRegion_bound hU.1
  obtain ⟨y,hy,p,hp⟩ := hU.exteriorPath hx R
  rw [radius,crad]
  apply csSup_le
  · have h0 := zero_mem_tileRegion hU.2.1
    exact ⟨0,fun _ => 0,rfl,differentiableOn_const _,fun _ _ => h0,by simp⟩
  · rintro t ⟨f,hf0,hf,hm,rfl⟩
    simpa only [center_norm] using Clearance.derivative_le_of_exterior_path hR hy p hp hm hf hf0

/-- This absolute constant is intentionally far from optimal. -/
def clearanceFraction : ℝ := 1/(1536*π)

theorem clearanceFraction_pos : 0 < clearanceFraction := by unfold clearanceFraction; positivity

theorem macroscopic_clearance : MacroscopicClearance clearanceFraction := by
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR U hU hlow _ x hx
  by_contra hb
  have h := radius_le_exterior_center hU hb
  have hx' : euclideanRadius x ≤ clearanceFraction*R := hx
  have hi := mul_le_mul_of_nonneg_left hx' (by positivity : 0 ≤ 256*π)
  have he : (256*π)*(clearanceFraction*R) = R/6 := by
    unfold clearanceFraction
    field_simp [Real.pi_pos.ne']
    ring
  linarith

theorem wiredPower_of_mesoscopic_and_circuit {p : ℝ} (hrs : AttachmentRSW p) (hLSW : DiskArmPower)
    (test : MesoscopicTests)
    (pairs : ∀ γ ∈ Ioo (0:ℝ) 1, ∃ β : ℝ, 0 < β ∧ CommonCircuitPower γ β) :
    ∃ η : ℝ, 0 < η ∧ WiredPower η :=
  wiredPower_of_mesoscopicTests hrs hLSW clearanceFraction_pos macroscopic_clearance test pairs

end
end KiwiLean.R398.Arm
