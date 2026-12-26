import KiwiLean.R404.QuadChain
import KiwiLean.R404.QuadCone

/-! A physical comparison criterion for moving marks.
At each fixed approach scale one bounded-length chain suffices.
Only the dilation loss has to become arbitrarily small. -/
namespace KiwiLean.R404.Triangular.QuadLimit
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Peel.KS.Hex Peel.SC Cardy Boundary
open Set MeasureTheory Filter Metric Real
open scoped Topology Classical
noncomputable section

variable {V W : Set Site} {B m δ : ℝ} {a b : ℂ} {n : ℕ}

def Match (V W : Set Site) (a b : ℂ) (B m δ : ℝ) (n : ℕ) :=
  ∃ (p q L H : ℝ) (x : ℂ), 0 < p ∧ 0 < q ∧ 1-p*q < δ ∧
    Fits V W p ∧ Fits W V q ∧ Chain V n x ∧
    m*L ≤ radius V ∧ m*H ≤ radius W ∧
    Cone V x a L B ∧ Cone W ((p:ℂ)*x) b H B

theorem Match.compare (h : Match V W a b B m δ n) (D : DiskMap V) (E : DiskMap W)
    (bp : 0 < B) (mp : 0 < m) :
    dist (D.project a) (E.project b) <
      2*(B*(slopeFactor m / holder)) + (2*δ)/(1/2)^n := by
  obtain ⟨p,q,L,H,x,pp,qp,sm,sub,rev,reach,le,ge,left,right⟩ := h
  obtain ⟨mem,deep⟩ := reach.depth D
  have move := scale_dist D E sub rev pp qp mem
  have low : dist (E.project ((p:ℂ)*x)) (D.project x) < (2*δ)/(1/2)^n := by
    rw [lt_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left deep dist_nonneg).trans_lt
      (move.trans_lt (by linarith))
  rw [dist_comm] at low
  have l := left.distance D bp mp le
  have r := right.distance E bp mp ge
  rw [dist_comm] at r
  linarith only [low,l,r,dist_triangle (D.project a) (D.project x) (E.project b),
    dist_triangle (D.project x) (E.project ((p:ℂ)*x)) (E.project b)]

theorem fence_small (B : ℝ) (ε : ℝ) (ep : 0 < ε) :
    ∃ m : ℝ, 0 < m ∧ 2*(B*(slopeFactor m / holder)) < ε := by
  have l : Tendsto (fun m : ℝ => m/1024) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  have f : Tendsto (fun m : ℝ => 2*(B*(slopeFactor m / holder))) atTop (𝓝 0) := by
    unfold slopeFactor
    simpa only [Function.comp_apply,mul_zero,zero_mul,zero_div] using
      ((((((tendsto_rpow_neg_atTop holder_pos).comp l).const_mul 1024).mul_const
        (((1:ℝ)/2)^(holder-1))).div_const holder).const_mul B).const_mul 2
  exact ((eventually_gt_atTop 0).and (f.eventually (gt_mem_nhds ep))).exists

#print axioms Match.compare

end
end KiwiLean.R404.Triangular.QuadLimit
