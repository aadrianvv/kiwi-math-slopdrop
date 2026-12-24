import KiwiLean.R404.Dec24GPSWiredCollarRadii

/-! Digital Euclidean disks with an off-centre observation have the
correct deterministic continuum conformal radius, including when both
the mesh and disk centre move. No formula or choice of Riemann maps,
no interface limit, and no rotation invariance are needed. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real Metric KiwiLean.R398.Arm
open scoped Topology

private theorem scale_dist {b:ℝ} (bp : 0<b) (x y:ℂ) :
    dist ((b:ℂ)*x) ((b:ℂ)*y)=b*dist x y := by
  rw [dist_eq_norm,dist_eq_norm,←mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos bp]

private theorem scaled_ball {s : ℝ} (sp : 0<s) (c w : ℂ) :
    w∈dilate s (ball c 1) ↔ dist w ((s:ℂ)*c)<s := by
  constructor
  · rintro ⟨v,h,rfl⟩
    rw [scale_dist sp]
    exact mul_lt_of_lt_one_right sp h
  · intro h
    let x := (s:ℂ)⁻¹*w
    have e : (s:ℂ)*x=w := by dsimp only [x];rw [←mul_assoc,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr sp.ne'),one_mul]
    refine ⟨x,?_,e⟩
    rw [←e,scale_dist sp] at h
    change dist x c<1
    exact (mul_lt_mul_iff_right₀ sp).mp ((mul_one s).symm ▸ h)

private theorem phase_dist (a b : ℝ) (x : ℂ) :
    dist ((a:ℂ)*x) ((b:ℂ)*x) = |a-b| * ‖x‖ := by
  rw [dist_eq_norm,←sub_mul,←Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]

theorem moving_disk_radius_error {R δ : ℝ} {o c : ℂ} (inside : ‖c‖<1)
    (near : dist ((R:ℂ)*c) o≤δ) (step : (δ+2)/(1-‖c‖)<R) :
    |radius (gpsCenterDisk o R)-R*crad (ball c 1)| ≤
      ((δ+2)/(1-‖c‖))*crad (ball c 1) := by
  let e:ℝ:=(δ+2)/(1-‖c‖)
  have σ0:0<1-‖c‖:=sub_pos.mpr inside
  have δ0:0≤δ:=(dist_nonneg.trans near)
  have ep :0<e:=div_pos (by linarith) σ0
  have priced:e*(1-‖c‖)=δ+2 := div_mul_cancel₀ _ σ0.ne'
  have small :0<R-e:=sub_pos.mpr step
  have big :0<R+e:=by linarith
  have centres' (k : ℝ) (p : |k-R|=e) :
      dist ((k:ℂ)*c) o ≤ e*‖c‖+δ := by
    calc _ ≤ dist ((k:ℂ)*c) ((R:ℂ)*c)+dist ((R:ℂ)*c) o :=dist_triangle _ _ _
         _ ≤ _ :=by rw [phase_dist,p]; linarith only [near]
  have s' : dist (((R-e:ℝ):ℂ)*c) o≤e*‖c‖+δ := centres' _ (by rw [show R-e-R= -e by ring,abs_neg,abs_of_pos ep])
  have b' : dist (((R+e:ℝ):ℂ)*c) o≤e*‖c‖+δ := centres' _ (by rw [add_sub_cancel_left,abs_of_pos ep])
  let D:=tileRegion (gpsCenterDisk o R)
  have lower : dilate (R-e) (ball c 1) ⊆ D := by
    intro w hw
    have h:=(scaled_ball small c w).mp hw
    apply circle_region_inner
    change dist w o < R-1
    nlinarith only [dist_triangle w (((R-e:ℝ):ℂ)*c) o,h,s',priced]
  have upper : D ⊆ dilate (R+e) (ball c 1) := by
    intro w hw
    have h:=circle_region_outer o R hw
    change dist w o≤R+1 at h
    apply (scaled_ball big c w).mpr
    have tri:=dist_triangle w o (((R+e:ℝ):ℂ)*c)
    rw [dist_comm o (((R+e:ℝ):ℂ)*c)] at tri
    nlinarith only [tri,h,b',priced]
  have zero : (0:ℂ)∈ball c 1 := by rwa [mem_ball,dist_zero_left]
  have bound : ball c 1 ⊆ closedBall 0 (1+‖c‖) := by
    intro y hy
    change dist y c<1 at hy
    rw [mem_closedBall,dist_zero_right]
    have t:=dist_triangle y c 0
    rw [dist_zero_right,dist_zero_right] at t
    linarith
  have origin : 0∈dilate (R-e) (ball c 1) := ⟨0,zero,mul_zero _⟩
  have bnd:=dilate_bound big bound
  have a:=crad_mono origin lower (upper.trans bnd)
  have b:=crad_mono (lower origin) upper bnd
  rw [crad_scale zero small bound] at a
  rw [crad_scale zero big bound] at b
  change |crad D-R*crad (ball c 1)|≤e*crad (ball c 1)
  exact abs_sub_le_iff.mpr ⟨by linarith only [b,show (R+e)*crad (ball c 1)=R*crad (ball c 1)+e*crad (ball c 1) by ring],
    by linarith only [a,show (R-e)*crad (ball c 1)=R*crad (ball c 1)-e*crad (ball c 1) by ring]⟩

#print axioms moving_disk_radius_error
end KiwiLean.R404.Triangular.RecordCross
end

