import KiwiLean.R404.Dec24GPSActualWiredSandwich
import KiwiLean.R398.ArmRadius

/-! A bounded microscopic displacement of the true GPS outer circle has
uniformly negligible relative conformal-radius cost, also for observations
off its centre. No boundary extension, conformal-map computation or
rotational symmetry of the triangular lattice is used. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Metric KiwiLean.R398.Arm

theorem circle_region_inner (o : ℂ) (b : ℝ) :
    ball o (b-1) ⊆ tileRegion (gpsCenterDisk o b) := by
  apply interior_maximal _ isOpen_ball
  intro z hz
  obtain ⟨s,hs⟩ := tile_near z
  have H := dist_triangle (center s) z o
  rw [dist_comm (center s) z] at H
  have m : s ∈ gpsCenterDisk o b := by
    change dist (center s) o ≤ b
    change dist z o < b-1 at hz
    linarith only [H,tile_bound hs,hz]
  exact mem_iUnion.mpr ⟨s,mem_iUnion.mpr ⟨m,hs⟩⟩

theorem circle_region_outer (o : ℂ) (b : ℝ) :
    tileRegion (gpsCenterDisk o b) ⊆ closedBall o (b+1) := by
  intro z hz
  obtain ⟨s,h⟩ := mem_iUnion.mp (interior_subset hz)
  obtain ⟨m,hs⟩ := mem_iUnion.mp h
  change dist (center s) o ≤ b at m
  change dist z o ≤ b+1
  linarith only [dist_triangle z (center s) o, tile_bound hs,m]

private theorem dilate_offcenter {o : ℂ} {r : ℝ} (large : 32≤r) (central : ‖o‖≤r/3) :
    closedBall o (r+4) ⊆ dilate (1+32/r) (ball o (r-4)) := by
  let t:ℝ := 32/r
  let c:ℝ := 1+t
  have rp : 0<r := by linarith only [large]
  have tp : 0<t := div_pos (by norm_num) rp
  have t1 : t≤1 := (div_le_one rp).mpr large
  have tr : t*r=32 := div_mul_cancel₀ _ rp.ne'
  have cp : 0<c := by dsimp [c]; positivity
  intro w hw
  change dist w o ≤ r+4 at hw
  let v : ℂ := (c:ℂ)⁻¹*w
  have wv : (c:ℂ)*v=w := by
    dsimp only [v]
    rw [←mul_assoc,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr cp.ne'),one_mul]
  have E : dist ((c:ℂ)*v) ((c:ℂ)*o) = c*dist v o := by
    rw [dist_eq_norm,dist_eq_norm,←mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos cp]
  have O : dist ((c:ℂ)*o) o=t*‖o‖ := by
    rw [dist_eq_norm,show (c:ℂ)*o-o=(t:ℂ)*o by dsimp only [c];push_cast;ring,
      norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos tp]
  refine ⟨v,?_,wv⟩
  change dist v o < r-4
  apply (mul_lt_mul_iff_right₀ cp).mp
  calc c*dist v o = dist w ((c:ℂ)*o) := by rw [←E,wv]
       _ ≤ dist w o + t*‖o‖ := by simpa only [dist_comm o ((c:ℂ)*o),O] using dist_triangle w o ((c:ℂ)*o)
       _ < c*(r-4) := by
         have mc := mul_le_mul_of_nonneg_left central tp.le
         dsimp only [c]
         nlinarith only [mc,hw,tr,t1]

/-- Comparison at the observation point 0; the circle centre can vary
with R, and the constants are uniform on the whole central third. -/
theorem wired_rim_radius_stability {o : ℂ} {r : ℝ} (large : 32≤r) (central : ‖o‖≤r/3) :
    r/2 ≤ radius (gpsCenterDisk o (r-3)) ∧
    radius (gpsCenterDisk o (r+3)) ≤ (1+32/r)*radius (gpsCenterDisk o (r-3)) := by
  let A:=tileRegion (gpsCenterDisk o (r-3))
  let B:=tileRegion (gpsCenterDisk o (r+3))
  have rp : 0<r := by linarith
  have small : ball (0:ℂ) (r/2) ⊆ A := by
    intro z hz
    apply circle_region_inner o (r-3)
    rw [mem_ball,dist_zero_right] at hz
    change dist z o < _
    have h := dist_triangle z 0 o
    rw [dist_zero_right,dist_zero_left] at h
    linarith only [h,hz,large,central]
  have bound (b:ℝ) (br : b≤r+3) : tileRegion (gpsCenterDisk o b) ⊆ closedBall 0 (2*r) := by
    intro z hz
    have H := (circle_region_outer o b hz)
    change dist z o ≤ b+1 at H
    rw [mem_closedBall,dist_zero_right]
    have h := dist_triangle z o 0
    rw [dist_zero_right,dist_zero_right] at h
    linarith only [h,H,br,large,central]
  have base : A ⊆ closedBall 0 (2*r) := bound _ (by linarith)
  have nonempty : 0∈A := small (mem_ball_self (by positivity))
  have bzero : 0∈B := by
    apply circle_region_inner
    rw [mem_ball,dist_zero_left]
    linarith only [central,large]
  have room : B ⊆ dilate (1+32/r) A := by
    intro w hw
    have h := circle_region_outer o (r+3) hw
    rw [show r+3+1=r+4 by ring] at h
    obtain ⟨v,m,e⟩:=dilate_offcenter large central h
    exact ⟨v,circle_region_inner o (r-3) (by rwa [show r-3-1=r-4 by ring]),e⟩
  have cp : 0<1+32/r := by positivity
  refine ⟨(crad_bounds (by positivity) small base).1,?_⟩
  change crad B ≤ _*crad A
  exact (crad_mono bzero room (dilate_bound cp base)).trans_eq (crad_scale nonempty cp base)

#print axioms wired_rim_radius_stability
end KiwiLean.R404.Triangular.RecordCross
end
