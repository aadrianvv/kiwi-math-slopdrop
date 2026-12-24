import KiwiLean.R033.HeightWeightInput
import KiwiLean.R033.HeightPolynomial
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
theorem physical_height_weight_input (F:FBM (1/2)):HeightWeightInput F:=by
  intro A K a0 k0
  obtain ⟨d,f,d0,fp,FH⟩:=uniform_fresh_height F
  let D:=sqrt 2*d
  have D0:0≤D:=mul_nonneg (sqrt_nonneg _) d0
  let m:=⌈K⌉₊
  let c:= A*((1+sqrt 2+D)^m)/f
  have c0:0≤c:=div_nonneg (mul_nonneg a0.le (pow_nonneg (by positivity) _)) fp.le
  let w:=fun q z=>heightMajor c m (blockHeight F q z)
  obtain ⟨C,cP,CP⟩:=physical_height_price F c m
  refine ⟨D,f,C,D0,fp,cP,w,?_⟩
  intro q pos
  have wm:Measurable (w q):=measurable_const.mul (measurable_const.add ((blockHeight_meas F q).pow_const m))
  have wp (z:F.Ω):0≤w q z:=mul_nonneg c0 (by have H:=pow_nonneg (blockHeight_nonneg F q z) m;linarith)
  have ss:{u|sqrt 2*canonicalHeight F q u≤D}={u|blockHeight F q u≤d}:=by
    ext z;exact mul_le_mul_iff_right₀ (sqrt_pos_of_pos (by norm_num:(0:ℝ)<2))
  refine ⟨wm,wp,(CP q pos).1,(CP q pos).2,ss ▸ FH pos,?_⟩
  intro z
  have h:=mul_le_mul_of_nonneg_left (height_power_major k0 D0 (blockHeight_nonneg F q z)) a0.le
  apply h.trans_eq
  dsimp only [w,heightMajor,c,m]
  field_simp [fp.ne']
#print axioms physical_height_weight_input
end KiwiLean.R033
