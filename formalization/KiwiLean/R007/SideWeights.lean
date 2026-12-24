import KiwiLean.R007.GeometricArrays
import Mathlib.Analysis.SpecificLimits.Normed
/-! Untruncated Durfee-side probabilities: the normalizer is finite and
strictly positive for every Boltzmann parameter q in the open unit interval. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007
open Filter Finset
open scoped Topology
def sideWeight (q:Tilt)(d:ℕ):ℝ := (q:ℝ)^(d^2)/(sideFactor q d)^2
def sideRatio (q:Tilt)(d:ℕ):ℝ := (q:ℝ)^(2*d+1)/(1-(q:ℝ)^(d+1))^2
def normalizer (q:Tilt):ℝ := ∑'d,sideWeight q d
theorem sideWeight_pos (q:Tilt)(d:ℕ):0<sideWeight q d :=
  div_pos (pow_pos q.property.1 _) (pow_pos (sideFactor_pos _ _) _)
theorem sideFactor_succ (q:Tilt)(d:ℕ):
    sideFactor q (d+1)=sideFactor q d*(1-(q:ℝ)^(d+1)) := by
  unfold sideFactor
  rw [Fin.prod_univ_castSucc]
  rfl
theorem sideWeight_succ (q:Tilt)(d:ℕ):
    sideWeight q (d+1)=sideWeight q d*sideRatio q d := by
  have K:(d+1)^2=d^2+(2*d+1) := by ring
  rw [sideWeight,sideWeight,sideRatio,sideFactor_succ,K,pow_add,mul_pow,mul_div_mul_comm]
theorem sideRatio_tendsto_zero (q:Tilt):
    Tendsto (sideRatio q) atTop (𝓝 0) := by
  have hQ:=tendsto_pow_atTop_nhds_zero_of_lt_one q.property.1.le q.property.2
  have a:Tendsto (fun n:ℕ=>(q:ℝ)^(n+1)) atTop (𝓝 0) := by
    simpa only [pow_succ,zero_mul] using hQ.mul_const (q:ℝ)
  have b:Tendsto (fun n:ℕ=>(q:ℝ)^(2*n+1)) atTop (𝓝 0) := by
    simpa only [two_mul,pow_add,pow_one,zero_mul] using (hQ.mul hQ).mul_const (q:ℝ)
  have den:Tendsto (fun n:ℕ=>(1-(q:ℝ)^(n+1))^2) atTop (𝓝 ((1-0:ℝ)^2)) :=
    (tendsto_const_nhds.sub a).pow _
  change Tendsto ((fun n : ℕ=>(q:ℝ)^(2*n+1)) / (fun n : ℕ=>(1-(q:ℝ)^(n+1))^2)) atTop (𝓝 0)
  simpa only [zero_div] using b.div den (by norm_num)
theorem sideWeight_summable (q:Tilt):Summable (sideWeight q) := by
  apply summable_of_ratio_norm_eventually_le (show (1/2:ℝ)<1 by norm_num)
  filter_upwards [(sideRatio_tendsto_zero q).eventually_lt_const (show (0:ℝ)<1/2 by norm_num)] with n hn
  rw [Real.norm_eq_abs,abs_of_pos (sideWeight_pos q _),Real.norm_eq_abs,
    abs_of_pos (sideWeight_pos q _),sideWeight_succ,mul_comm (sideWeight q n)]
  exact mul_le_mul_of_nonneg_right hn.le (sideWeight_pos q n).le
theorem normalizer_pos (q:Tilt):0<normalizer q :=
  (sideWeight_summable q).tsum_pos (fun i=>(sideWeight_pos q i).le) 0 (sideWeight_pos q 0)
#print axioms sideWeight_succ
#print axioms sideWeight_summable
#print axioms normalizer_pos
end KiwiLean.R007