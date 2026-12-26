import KiwiLean.R404.QuadRadial

/-! For a whole radial cone, a geometric approximation by
dilations already gives the matched chains. No chain estimate
or derivative bound remains in the hypotheses. -/
namespace KiwiLean.R404.Triangular.QuadLimit
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Peel.KS.Hex Peel.SC Cardy Boundary
open Set MeasureTheory Filter Metric Real
open scoped Topology Classical
noncomputable section

variable {V : Set Site} {z : ℂ} {B L : ℝ}

theorem Cone.radius_bound (h : Cone V 0 z L B) (D : DiskMap V) :
    L/2 ≤ radius V := by
  have lp := h.width
  have sub : ball (0:ℂ) (L/2) ⊆ tileRegion V := by
    simpa only [Complex.ofReal_zero,zero_mul,sub_zero,mul_one_div] using
      h.ray (u:=0) ⟨le_rfl,zero_lt_one⟩
  have into : MapsTo D.project (ball 0 (L/2)) (closedBall (D.project 0) 1) := by
    rw [D.back_zero]
    exact fun _ hx => ball_subset_closedBall (D.onto (sub hx))
  have le := Complex.norm_deriv_le_div_of_mapsTo_ball (D.back.1.mono sub) into (half_pos lp)
  rw [D.deriv_project,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos D.pos,
    ← one_div,div_le_div_iff₀ D.pos (half_pos lp),one_mul,one_mul] at le
  exact le

theorem Cone.matched {W : Set Site} {w : ℂ} {H p q t m δ : ℝ} {k : ℕ}
    (a : Cone V 0 z L B) (b : Cone W 0 w H B) (D : DiskMap V) (E : DiskMap W)
    (tp : 0 < t) (ts : t < 1) (tiny : m*t ≤ 1) (kp : 0 < k) (fine : 30*B ≤ k*t)
    (pp : 0 < p) (qp : 0 < q) (loss : 1-p*q < δ)
    (sub : Fits V W p) (rev : Fits W V q)
    (near : dist ((p:ℂ)*z) w ≤ t*H/4) : Match V W z w (2*B+1) m δ k := by
  refine ⟨p,q,t*L/2,t*H/2,_,pp,qp,loss,sub,rev,a.chain tp ts kp fine,
    ?_,?_,a.subcone tp ts (by rw [dist_self];have := a.width;positivity),b.subcone tp ts ?_⟩
  · linarith only [mul_le_mul_of_nonneg_right tiny a.width.le,a.radius_bound D]
  · linarith only [mul_le_mul_of_nonneg_right tiny b.width.le,b.radius_bound E]
  rw [mul_left_comm,dist_eq_norm,← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (sub_pos.mpr ts),← dist_eq_norm]
  exact (mul_le_of_le_one_left dist_nonneg (sub_le_self _ tp.le)).trans near

#print axioms Cone.matched

end
end KiwiLean.R404.Triangular.QuadLimit
