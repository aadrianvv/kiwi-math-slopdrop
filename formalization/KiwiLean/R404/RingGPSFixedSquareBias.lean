import KiwiLean.R404.Dec23ClockDiskCore
import KiwiLean.R404.Dec25GPSFixedSnapshotNormalization
import KiwiLean.R404.Dec23GPSUniformMarks
/-! # The published λ=−1 slice uses the actual GPS one-hex to square clock
The only large-scale estimate used here is positivity of an unspecified
limiting square coefficient. Positivity on every smaller mesh follows by
monotonicity of the literal four-arm event, rather than a new source input. -/
noncomputable section
namespace KiwiLean.R404.Triangular.DiskThreshold
open Set Filter Clock GPSFixedSnapshot
open scoped Topology
def fixedSquareArm (n:ℕ):ℝ:=fourArm (meshRadius n)
theorem fixedSquareArm_nonneg (n:ℕ):0≤fixedSquareArm n:=Clock.weight_nonneg _
theorem fixedSquareArm_pos {c:ℝ} (cp:0<c)(L:Sharp fourArm c)(n:ℕ):0<fixedSquareArm n:=by
  have req:1≤meshRadius n:=by exact le_add_of_nonneg_left (Nat.cast_nonneg n)
  obtain ⟨t,raw,rt⟩:=((L.eventually (eventually_gt_nhds cp)).and
    (eventually_ge_atTop (meshRadius n))).exists
  have tp:1≤t:=req.trans rt
  have pos:0<fourArm t:=pos_of_mul_pos_left raw (Real.rpow_nonneg (zero_le_one.trans tp) _)
  rw [fourArm_eq tp] at pos
  rw [fixedSquareArm,fourArm_eq req]
  exact pos.trans_le (weight_mono (by
    rintro z ⟨w,zw,high⟩
    exact ⟨w,zw,rt.trans high⟩))
def fixedSquareBias (n:ℕ):GPSMarks.Bias:= ⟨minusOneBias fixedSquareArm n,by
  have rate:0≤snapshotRate fixedSquareArm n:=div_nonneg (Real.rpow_nonneg (meshRadius_pos n).le _) (fixedSquareArm_nonneg n)
  have exp:=Real.exp_le_one_iff.mpr (neg_nonpos.mpr rate)
  exact ⟨div_nonneg (Real.exp_pos _).le (by norm_num), (div_le_one (by norm_num : (0:ℝ)<2)).mpr (exp.trans (by norm_num))⟩⟩
theorem actual_gps_negative_raw {c:ℝ} (cp:0<c)(L:Sharp fourArm c):
    Tendsto (fun n:ℕ=>((fixedSquareBias n:ℝ)-1/2)*((n+1:ℕ):ℝ)^(3/4:ℝ))
      atTop (𝓝 (-(1/(2*c)))):=by
  have R:Tendsto meshRadius atTop atTop:=
    tendsto_atTop_add_const_right atTop (1:ℝ) (tendsto_natCast_atTop_atTop (R:=ℝ))
  have g:Tendsto (fun n=>fixedSquareArm n*(meshRadius n)^(5/4:ℝ)) atTop (𝓝 c):=L.comp R
  simpa only [fixedSquareBias,Nat.cast_succ,meshRadius] using
    fixed_negative_raw_limit (fixedSquareArm_pos cp L) cp g
#print axioms fixedSquareArm_pos
#print axioms actual_gps_negative_raw
end KiwiLean.R404.Triangular.DiskThreshold
