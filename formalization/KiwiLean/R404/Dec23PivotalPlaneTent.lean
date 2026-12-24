import KiwiLean.R404.Dec23PivotalTentCounting
import Mathlib.Topology.ContinuousMap.Bounded.Normed
/-! An actual fixed bounded continuous test in the equilateral complex plane.
The axial tent is evaluated on mesh vertices exactly, including its support
and full deterministic Riemann normalization. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology BigOperators Classical BoundedContinuousFunction
namespace KiwiLean.R404.Triangular.PivotalTest
open KiwiLean.R398.Arm

def axial (z:ℂ) : ℝ := max |z.re-z.im/sqrt 3| |2*z.im/sqrt 3|

theorem axial_nonneg (z:ℂ) : 0 ≤ axial z := (abs_nonneg _).trans (le_max_left _ _)
theorem continuous_axial : Continuous axial := by unfold axial;fun_prop

theorem axial_smul {t:ℝ} (tp:0≤t) (z:ℂ) : axial (t • z)=t*axial z := by
  simp only [axial,Complex.smul_re,Complex.smul_im,smul_eq_mul]
  rw [show t*z.re-t*z.im/sqrt 3=t*(z.re-z.im/sqrt 3) by ring,
      show 2*(t*z.im)/sqrt 3=t*(2*z.im/sqrt 3) by ring,abs_mul,abs_mul,abs_of_nonneg tp,mul_max_of_nonneg _ _ tp]

theorem axial_center (x:Site): axial (center x)=(siteRadius x:ℝ) := by
  have sp:0<sqrt 3:=by positivity
  have im:(sqrt 3*(x.2:ℝ)/2)/sqrt 3=(x.2:ℝ)/2:=by field_simp
  have im':2*(sqrt 3*(x.2:ℝ)/2)/sqrt 3=(x.2:ℝ):=by field_simp
  have cast (n:ℤ):(n.natAbs:ℝ)=|(n:ℝ)| := by
    simpa only [Int.cast_natCast,Int.cast_abs] using congrArg (fun z:ℤ=>(z:ℝ)) (Int.natCast_natAbs n)
  change max |(x.1:ℝ)+x.2/2-(sqrt 3*(x.2:ℝ)/2)/sqrt 3| |2*(sqrt 3*(x.2:ℝ)/2)/sqrt 3| = _
  rw [im,im',add_sub_cancel_right]
  simp only [siteRadius,Nat.cast_max,cast]

theorem norm_le_three_axial (z:ℂ):‖z‖ ≤ 3*axial z := by
  have sp:0<sqrt 3:=by positivity
  have less:sqrt 3 ≤ 2:=by rw [Real.sqrt_le_iff];norm_num
  have A: |z.re-z.im/sqrt 3| ≤ axial z:=le_max_left _ _
  have B: |2*z.im/sqrt 3| ≤ axial z:=le_max_right _ _
  rw [abs_div,abs_mul,abs_of_pos sp,abs_of_pos (by norm_num : (0:ℝ)<2)] at B
  have B':2*|z.im| ≤ axial z*sqrt 3:=(div_le_iff₀ sp).mp B
  have I:|z.im| ≤ axial z:=by linarith only [B',mul_le_mul_of_nonneg_left less (axial_nonneg z)]
  have I':|z.im/sqrt 3| ≤ axial z:=by
    rw [abs_div,abs_of_pos sp,div_le_iff₀ sp]
    linarith only [B',abs_nonneg z.im]
  have re:=abs_add_le (z.re-z.im/sqrt 3) (z.im/sqrt 3)
  rw [sub_add_cancel] at re
  linarith only [Complex.norm_le_abs_re_add_abs_im z,A,I,I',re]

def hat (b:ℝ) (z:ℂ):ℝ:=max 0 (1-axial z/b)
theorem hat_mem {b:ℝ} (bp:0<b) (z:ℂ):hat b z∈Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _,max_le (by norm_num) (sub_le_self _ (div_nonneg (axial_nonneg z) bp.le))⟩

def bump (b:ℝ) (bp:0<b):ℂ →ᵇ ℝ:=
  BoundedContinuousFunction.ofNormedAddCommGroup (hat b) (continuous_const.max (continuous_const.sub (continuous_axial.div_const b))) 1
    (fun z=>by rw [Real.norm_eq_abs,abs_of_nonneg (hat_mem bp z).1];exact (hat_mem bp z).2)

theorem bump_zero_of_far {b:ℝ} (bp:0<b) {z:ℂ} (far:3*b ≤ ‖z‖):bump b bp z=0 := by
  apply max_eq_left
  have h:b ≤ axial z:=by linarith only [far,norm_le_three_axial z]
  linarith only [(le_div_iff₀ bp).mpr (show 1*b ≤ axial z by simpa only [one_mul] using h)]

def mesh (R:ℝ) (x:Site):ℂ:=R⁻¹ • center x
def bumpVolume (b R:ℝ) (bp:0<b):ℝ:=(∑x∈box ⌊b*R⌋₊,bump b bp (mesh R x))/R^2

theorem sample {b R:ℝ} (bp:0<b) (rp:0<R) (x:Site):
    bump b bp (mesh R x)=max 0 (1-(siteRadius x:ℝ)/(b*R)) := by
  change max 0 (1-axial (R⁻¹ • center x)/b)=_
  rw [axial_smul (inv_nonneg.mpr rp.le),axial_center]
  congr 2
  ring

theorem sample_off {b R:ℝ} (bp:0<b) (rp:0<R) {x:Site} (out:x∉box ⌊b*R⌋₊):
    bump b bp (mesh R x)=0 := by
  rw [sample bp rp]
  apply max_eq_left
  have gt:b*R < (siteRadius x:ℝ):=lt_of_not_ge (fun h=>out (mem_box.mpr ((Nat.le_floor_iff (mul_pos bp rp).le).mpr h)))
  linarith only [(lt_div_iff₀ (mul_pos bp rp)).mpr (show 1*(b*R)<(siteRadius x:ℝ) by simpa only [one_mul] using gt)]

theorem volume_limit {b:ℝ} (bp:0<b) : Tendsto (fun R=>bumpVolume b R bp) atTop (𝓝 (4/3*b^2)) := by
  have dil:Tendsto (fun R:ℝ=>b*R) atTop atTop := (tendsto_const_mul_atTop_of_pos bp).mpr tendsto_id
  refine ((pyramid_density.comp dil).mul_const (b^2)).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R rp
  have sum:(∑x∈box ⌊b*R⌋₊,bump b bp (mesh R x))=raw (b*R) ⌊b*R⌋₊/(b*R) := by
    rw [raw,Finset.sum_div]
    refine Finset.sum_congr rfl ?_
    intro x hx
    have le:(siteRadius x:ℝ) ≤ b*R:=(Nat.le_floor_iff (mul_pos bp rp).le).mp (mem_box.mp hx)
    have one:(siteRadius x:ℝ)/(b*R) ≤ 1:=(div_le_one (mul_pos bp rp)).mpr le
    rw [sample bp rp,max_eq_right (sub_nonneg.mpr one)]
    field_simp
  change raw (b*R) ⌊b*R⌋₊/(b*R)^3*b^2=_ 
  rw [bumpVolume,sum]
  field_simp

#print axioms axial_center
#print axioms bump_zero_of_far
#print axioms sample_off
#print axioms volume_limit
end KiwiLean.R404.Triangular.PivotalTest