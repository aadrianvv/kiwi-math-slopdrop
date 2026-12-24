import KiwiLean.P5e.RestartLaw

namespace KiwiLean.P5e.Restart
open MeasureTheory ProbabilityTheory Filter Set KiwiLean.P5d
open scoped NNReal ENNReal Topology

noncomputable section
set_option maxHeartbeats 1000000

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : Ω → ℕ → VectorD 2} {B : ProbabilityMeasure Piece} {N : ℕ}

def scale (r : ℝ≥0) (x : Path) : Path where
  toFun t := (√(r:ℝ))⁻¹ • x (r*t)
  continuous_toFun := by
    have hc : Continuous (fun t : ℝ≥0 => r*t) :=
      (show Continuous (fun _ : ℝ≥0 => r) from continuous_const).mul continuous_id
    have hx : Continuous (fun t : ℝ≥0 => x (r*t)) := x.continuous.comp hc
    change Continuous (((√(r:ℝ))⁻¹) • (fun t : ℝ≥0 => x (r*t)))
    exact hx.const_smul ((√(r:ℝ))⁻¹)

@[simp] theorem scale_apply (r : ℝ≥0) (x : Path) (t : ℝ≥0) :
    scale r x t = (√(r:ℝ))⁻¹ • x (r*t) := rfl

theorem scale_meas (r : ℝ≥0) : Measurable (scale r) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  change Measurable (((√(r:ℝ))⁻¹) • (fun x : Path => x (r*t)))
  have hx : Continuous (fun x : Path => x (r*t)) := continuous_eval_const _
  exact (hx.const_smul ((√(r:ℝ))⁻¹)).measurable

theorem scale_mul (r s : ℝ≥0) (x : Path) : scale r (scale s x) = scale (r*s) x := by
  apply ContinuousMap.ext
  intro t
  simp only [scale_apply,smul_smul,NNReal.coe_mul,mul_left_comm s r t,mul_assoc]
  rw [Real.sqrt_mul (show 0 ≤ (r:ℝ) from r.property),mul_inv]

@[simp] theorem scale_one (x : Path) : scale 1 x = x := by
  apply ContinuousMap.ext
  intro t
  simp

theorem addr_time (hN : 0 < N) (i : ℕ) (u : ↥unitInterval) :
    ((N:ℝ≥0)⁻¹) * (i + time u) =
      (address hN i).1 + time (blockTime hN (address hN i).2 u) := by
  have hp : (0:ℝ) < N := by exact_mod_cast hN
  have he : (N:ℝ) * ((i/N:ℕ):ℝ) + ((i%N:ℕ):ℝ) = i := by
    exact_mod_cast Nat.div_add_mod i N
  apply NNReal.eq
  simp only [NNReal.coe_mul,NNReal.coe_inv,NNReal.coe_add,NNReal.coe_natCast,
    time_coe,blockTime,address]
  field_simp
  linarith

theorem stitch_divide (hN : 0 < N) (w : Tape) :
    scale ((N:ℝ≥0)⁻¹) (stitch w) = stitch (divide hN w) := by
  refine path_ext (by simp) fun i => ?_
  apply ContinuousMap.ext
  intro u
  rw [cut_stitch]
  let b := (address hN i).2
  let k := (address hN i).1
  have he (v : ↥unitInterval) :
      scale ((N:ℝ≥0)⁻¹) (stitch w) (i + time v) =
        √(N:ℝ) • (stitch w k + (w k (blockTime hN b v) - w k 0)) := by
    have hh := cut_stitch w k (blockTime hN b v)
    change stitch w (k+time (blockTime hN b v)) - stitch w k = _ at hh
    rw [scale_apply,NNReal.coe_inv,NNReal.coe_natCast,Real.sqrt_inv,inv_inv,addr_time hN]
    rw [← hh,add_sub_cancel]
  have h₀ := he 0
  rw [time_zero,add_zero] at h₀
  change scale ((N:ℝ≥0)⁻¹) (stitch w) (i+time u) - scale ((N:ℝ≥0)⁻¹) (stitch w) i =
    √(N:ℝ) • (w k (blockTime hN b u)-w k (blockTime hN b 0)) -
    √(N:ℝ) • (w k (blockTime hN b 0)-w k (blockTime hN b 0))
  rw [he,h₀,← smul_sub,add_sub_add_left_eq_sub,sub_sub_sub_cancel_right,
    sub_self,smul_zero,sub_zero]

theorem scale_reciprocal (hB : BrownianMesh X μ B) (hN : 0 < N) :
    (Law B).map (scale ((N:ℝ≥0)⁻¹)) = Law B := by
  rw [Law,Measure.map_map (scale_meas _) stitch_meas]
  have he : scale ((N:ℝ≥0)⁻¹) ∘ stitch = stitch ∘ divide hN := funext (stitch_divide hN)
  rw [he,← Measure.map_map stitch_meas (divide_meas hN),divide_map hB]

theorem scale_integer (hB : BrownianMesh X μ B) (hN : 0 < N) :
    (Law B).map (scale (N:ℝ≥0)) = Law B := by
  have he := congrArg (fun ν : Measure Path => ν.map (scale (N:ℝ≥0)))
    (scale_reciprocal hB hN)
  have hn : (N:ℝ≥0) ≠ 0 := by positivity
  change ((Law B).map _).map _ = _ at he
  rw [Measure.map_map (scale_meas _) (scale_meas _)] at he
  have hc : scale (N:ℝ≥0) ∘ scale ((N:ℝ≥0)⁻¹) = id := by
    funext x
    rw [Function.comp_apply,scale_mul,mul_inv_cancel₀ hn,scale_one,id_eq]
  rw [hc,Measure.map_id] at he
  exact he.symm

theorem scale_ratio (hB : BrownianMesh X μ B) {m : ℕ} (hm : 0 < m) (hN : 0 < N) :
    (Law B).map (scale ((m:ℝ≥0)/N)) = Law B := by
  have he : scale ((m:ℝ≥0)/N) = scale m ∘ scale ((N:ℝ≥0)⁻¹) := by
    funext x
    rw [Function.comp_apply,scale_mul,div_eq_mul_inv]
  rw [he,← Measure.map_map (scale_meas _) (scale_meas _),scale_reciprocal hB hN,
    scale_integer hB hm]

end
end KiwiLean.P5e.Restart
