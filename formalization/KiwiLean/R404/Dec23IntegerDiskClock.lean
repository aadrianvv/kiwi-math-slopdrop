import KiwiLean.R404.Dec23BiasMeshProbability
import KiwiLean.R404.Dec23ClockDiskCore
import Mathlib.Analysis.SpecificLimits.Basic
/-! Honest spatial/time calibration for the integer mesh in
Ahlberg–Steif–Pete. Its linear bias clock is Euclidean, not the
distinct Cartesian square arm. Radius rounding costs a factor ->1. -/
noncomputable section
namespace KiwiLean.R404.Triangular.DiskThreshold
open Set Filter Real
open scoped ENNReal Topology
def integerRadius (R:ℝ):ℕ:=⌊R⌋₊+1
theorem integerRadius_pos (R:ℝ):0<(integerRadius R:ℝ):= by exact_mod_cast Nat.zero_lt_succ (⌊R⌋₊)
theorem integerRadius_diverges:Tendsto integerRadius atTop atTop:=
  (tendsto_add_atTop_nat 1).comp tendsto_nat_floor_atTop
theorem integerRadius_ratio:Tendsto (fun R:ℝ=>(integerRadius R:ℝ)/R) atTop (𝓝 1):=by
  have inv:Tendsto (fun R:ℝ=>1/R) atTop (𝓝 0):=by simpa only [one_div] using (tendsto_inv_atTop_zero:Tendsto (fun R:ℝ=>R⁻¹) atTop (𝓝 0))
  simpa only [integerRadius,Nat.cast_add,Nat.cast_one,add_div,add_zero] using tendsto_nat_floor_div_atTop.add inv

def linearTime (a:ℕ→ℝ)(p:Set.Icc (0:ℝ) 1)(n:ℕ):ℝ:=((p:ℝ)-1/2)*(n:ℝ)^2*a n

theorem disk_time {a:ℕ→ℝ}{d:ℝ}
    (sharp:Tendsto (fun n:ℕ=>a n*(n:ℝ)^(5/4:ℝ)) atTop (𝓝 d))(t:ℝ):
    Tendsto (fun R:ℝ=>linearTime a (nearCriticalProbability t R) (integerRadius R)) atTop (𝓝 (t*d)):=by
  have s:=sharp.comp integerRadius_diverges
  have one:Tendsto (fun R:ℝ=>((integerRadius R:ℝ)/R)^(3/4:ℝ)) atTop (𝓝 1):=by
    simpa only [Real.one_rpow] using integerRadius_ratio.rpow_const (p:=(3/4:ℝ)) (Or.inl one_ne_zero)
  have both:=((s.mul one).const_mul t)
  rw [mul_one] at both
  apply both.congr'
  filter_upwards [nearCriticalProbability_eventually_eq t,eventually_gt_atTop (0:ℝ)] with R eq rp
  let n:ℝ:=integerRadius R
  have np:0<n:=integerRadius_pos R
  change t*((a (integerRadius R)*n^(5/4:ℝ))*(n/R)^(3/4:ℝ))=_
  unfold linearTime
  rw [eq,Real.div_rpow np.le rp.le,Real.rpow_neg rp.le,add_sub_cancel_left]
  change t*(a (integerRadius R)*n^(5/4:ℝ)*(n^(3/4:ℝ)/R^(3/4:ℝ)))=t*(R^(3/4:ℝ))⁻¹*n^2*a (integerRadius R)
  have power:n^(5/4:ℝ)*n^(3/4:ℝ)=n^2:=by rw [←Real.rpow_add np];norm_num
  rw [←power];ring

theorem disk_time_from_actual_arm {T:ℝ→Set Site}{C d:ℝ}(disk:Clock.DiskInput T C d)(t:ℝ):
    Tendsto (fun R:ℝ=>linearTime (fun n=>Clock.weight (Clock.diskExit n))
      (nearCriticalProbability t R) (integerRadius R)) atTop (𝓝 (t*d)):=
  disk_time (disk.center.comp tendsto_natCast_atTop_atTop) t

#print axioms integerRadius_ratio
#print axioms disk_time_from_actual_arm
end KiwiLean.R404.Triangular.DiskThreshold