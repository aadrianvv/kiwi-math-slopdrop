import KiwiLean.R404.RingReplicaPhysicalScale
/-! # Exact open charts and physical rescaling for the original lattice map -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel
open Set Metric Complex KiwiLean.R404.Triangular
theorem conformal_core_open {V:Set Site} (D:DiskMap V) {t:ℝ} (t1:t≤1):
    IsOpen (conformalCore D t):=by
  have eq:conformalCore D t=tileRegion V∩D.project ⁻¹' ball 0 t:=by
    ext z
    constructor
    · rintro ⟨w,mem,rfl⟩
      have inside: w∈ball (0:ℂ) 1:=ball_subset_ball t1 mem
      exact ⟨D.into inside,by change D.project (D.map w)∈ball (0:ℂ) t;rwa [D.left (ball_subset_closedBall inside)]⟩
    rintro ⟨inV,hit⟩
    exact ⟨_,hit,D.right (subset_closure inV)⟩
  rw [eq]
  exact D.back.1.continuousOn.isOpen_inter_preimage isOpen_interior isOpen_ball
theorem dilate_open {c:ℝ} (cp:0<c) {E:Set ℂ} (op:IsOpen E):
    IsOpen (dilate c E):=by
  have nz:(c:ℂ)≠0:=by exact_mod_cast cp.ne'
  exact (Homeomorph.mulLeft₀ (c:ℂ) nz).isOpenMap _ op
theorem dilate_from_preimage {c:ℝ} (cp:0<c) {K U:Set ℂ}
    (sub:{z:ℂ|(c:ℂ)*z∈K}⊆U) : K⊆dilate c U :=by
  have nz:(c:ℂ)≠0:=by exact_mod_cast cp.ne'
  intro w hw
  have eq:(c:ℂ)*((c:ℂ)⁻¹*w)=w:=mul_inv_cancel_left₀ nz w
  exact ⟨_,sub (by change (c:ℂ)*((c:ℂ)⁻¹*w)∈K;rwa [eq]),eq⟩
#print axioms conformal_core_open
#print axioms dilate_open
#print axioms dilate_from_preimage
end KiwiLean.R398.Arm.Transform.Stop.Peel
