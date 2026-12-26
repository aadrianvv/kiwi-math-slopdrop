import KiwiLean.R404.DriveDomainTest

/-! Kernel limits are unchanged by rotations tending to the identity.
An arbitrary pointed chart can be matched to a corner within this error. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

open Metric Boundary

def turnSet (u : ℂ) (A : Set ℂ) := (fun z => u*z) '' A

theorem turn_exhausts {A : ℕ → Set ℂ} {D : Set ℂ} (o : IsOpen D) (ex : Exhausts A D)
    {u : ℕ → ℂ} (unit : ∀ n, ‖u n‖ = 1) (lim : Tendsto u atTop (𝓝 1)) :
    Exhausts (fun n => turnSet (u n) (A n)) D := by
  apply finite_capture
  intro x hx
  obtain ⟨r,rp,sub⟩ := nhds_basis_closedBall.mem_iff.mp (o.mem_nhds hx)
  have near : Tendsto (fun n => u n*x) atTop (𝓝 x) := by simpa using lim.mul_const x
  refine ⟨r/2,half_pos rp,?_⟩
  filter_upwards [ex _ (isCompact_closedBall _ _) sub,
    near.eventually (ball_mem_nhds x (half_pos rp))] with n captured close y hy
  have nz : u n ≠ 0 := norm_ne_zero_iff.mp ((unit n).trans_ne one_ne_zero)
  refine ⟨(u n)⁻¹*y,captured ?_,mul_inv_cancel_left₀ nz y⟩
  rw [mem_closedBall,dist_eq_norm,← one_mul ‖_‖,← unit n,← norm_mul,
    mul_sub,mul_inv_cancel_left₀ nz,← dist_eq_norm]
  exact (dist_triangle y x (u n*x)).trans (by
    rw [dist_comm x]; exact (add_le_add (mem_ball.mp hy).le (mem_ball.mp close).le).trans
      (add_halves r).le)

theorem CoreLimit.rotated {A : ℕ → Set ℂ} {D : Set ℂ} (h : CoreLimit A D)
    {u : ℕ → ℂ} (unit : ∀ n, ‖u n‖ = 1) (lim : Tendsto u atTop (𝓝 1)) :
    CoreLimit (fun n => turnSet (u n) (A n)) D := by
  obtain ⟨o,c,z,ex,maximal⟩ := h
  refine ⟨o,c,z,turn_exhausts o ex unit lim,?_⟩
  intro l hl G op conn member safe
  apply maximal l hl G op conn member
  have inv : Tendsto (fun n => (u (l n))⁻¹) atTop (𝓝 1) := by
    simpa using (lim.comp hl).inv₀ one_ne_zero
  have turnBack := turn_exhausts op safe (fun n => by rw [norm_inv,unit,inv_one]) inv
  intro K comp sub
  filter_upwards [turnBack K comp sub] with n hn x hx
  obtain ⟨y,⟨w,hw,rfl⟩,rfl⟩ := hn hx
  have nz : u (l n) ≠ 0 := norm_ne_zero_iff.mp ((unit _).trans_ne one_ne_zero)
  change (u (l n))⁻¹ * (u (l n) * w) ∈ A (l n)
  rwa [inv_mul_cancel_left₀ nz]

theorem tip_match {U : Set Site} (dom : Domain U) (D : Pointed U) :
    ∃ E : Pointed U, ∃ u : ℂ, Corner (E.edge 0) ∧ ‖u‖ = 1 ∧
      dist u 1 ≤ tileConstant * radius U ^ (-holder) ∧
      ∀ S : Set ℂ, D.relative '' S = turnSet u (E.relative '' S) := by
  obtain ⟨s,_,corner,x,hx,a,b⟩ := D.corner_near dom 0
  refine ⟨D.repoint s,direction s,by rwa [D.repoint_edge,add_zero],Boundary.unit _,?_,?_⟩
  · have near := D.toDiskMap.power_mesh x hx _ a _ b
    rwa [← D.relative_dist,D.relative_edge,D.relative_edge,at_zero] at near
  intro S
  unfold turnSet
  rw [Set.image_image]
  have nz : direction s ≠ 0 := norm_ne_zero_iff.mp ((Boundary.unit s).trans_ne one_ne_zero)
  apply congrArg (· '' S)
  funext z
  change D.d⁻¹ * D.project z = direction s * ((D.d * direction s)⁻¹ * D.project z)
  rw [mul_inv_rev,mul_assoc,mul_inv_cancel_left₀ nz]

#print axioms CoreLimit.rotated
#print axioms tip_match

end
end KiwiLean.R404.Triangular.Drive
