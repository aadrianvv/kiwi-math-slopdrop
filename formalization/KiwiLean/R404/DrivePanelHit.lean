import KiwiLean.R404.DrivePanelExit
import KiwiLean.R404.DrivePanelNear
import KiwiLean.R404.DrivePanelBudget

/-! The continuum probe observable reads the union of four
ordinary open crossings in the original field. Its boundary regularity
is paid by the four existing terminal estimates. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

open Metric QuadLimit
namespace Rhombus
open Square GPSPlane.Cutoff.Moment GPSPlane.Cutoff.Moment.Seam
open GPSPlane.Cutoff.Moment.Banks GPSPlane.Cutoff.Moment.Banks.Exact RimRead

variable {k n : ℕ} {P : Rect}

def arm (k : ℕ) (P : Rect) (n : ℕ) :=
  ⋃ s : Side, event (board k) P (wall k s) true n

theorem InteriorPort.hit_eq (a : InteriorPort k P) (kp : 0 < k) (np : 0 < n) :
    hit (window k P) (k*n) = arm k P n := by
  ext ω
  simp only [hit,arm,event,signed,openPath,ite_true,mem_iUnion,Set.mem_ofPred_eq,
    board_sites,wall_scaled]
  constructor
  · rintro ⟨x,w,m⟩
    have pin := window_center kp m
    have inside := Rect.inside_sub (scale_inside a.inside n) pin
    rw [board_sites] at inside
    obtain ⟨s,y,hy,walk⟩ := reaches_wall inside w
    exact ⟨s,x,pin,y,hy,walk⟩
  rintro ⟨s,x,hx,y,hy,walk⟩
  exact ⟨x,wired_of_walk hy walk,center_in_window kp np hx⟩

theorem InteriorPort.charged (a : InteriorPort k P) (kp : 0 < k) (np : 0 < n)
    {r : ℕ} (size : r ≤ n) {δ : ℝ} (tiny : 2*(δ*(k*n:ℕ)) ≤ r) :
    nearHit (window k P) δ (k*n) \ hit (window k P) (k*n) ⊆ ⋃ s, chargeAt k P n r s := by
  rw [a.hit_eq kp np]
  rintro ω ⟨⟨x,hx,near⟩,out⟩
  obtain ⟨w,hw,close⟩ := mem_thickening_iff.mp near
  have cmp := close_to_window kp hw (x:=x) (r:=r)
    ((mul_le_mul_of_nonneg_left close.le (by norm_num : (0:ℝ) ≤ 2)).trans tiny)
  obtain ⟨s,y,hy,walk⟩ := reaches_wall (a.stays size cmp) hx
  refine mem_iUnion.mpr ⟨s,true,?_⟩
  intro eq
  apply out
  apply mem_iUnion.mpr
  refine ⟨s,eq.mp ?_⟩
  rw [board_sites,wall_scaled]
  exact ⟨x,cmp,y,Rect.self_grow _ _ hy,walk⟩

theorem InteriorPort.robust (a : InteriorPort k P) (kp : 0 < k) :
    Robust (window k P) (fun n => k*n) := by
  intro ε pos
  obtain ⟨δ,p,cost⟩ := port_budget kp pos
  refine ⟨δ,p,?_⟩
  filter_upwards [cost,eventually_gt_atTop 0] with n ok np
  obtain ⟨r,size,tiny,low⟩ := ok
  exact (measureReal_mono (a.charged kp np size tiny)).trans (low P a)

#print axioms InteriorPort.robust

end Rhombus

end
end KiwiLean.R404.Triangular.Drive
