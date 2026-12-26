import KiwiLean.R033.LogTruncation
import Mathlib.Analysis.SpecificLimits.Normed
/-! Exact dyadic choices behind the block coupling: no rounding of
groups, and exponential scalar transport losses on top of the original
logarithmic moment. The grid scale may use a very small exponent. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real
open scoped ENNReal Topology
def groupLength (i:ℕ):ℕ:=2^(i/2)
def groupCount (i:ℕ):ℕ:=2^(i-i/2)
def meshSize (i:ℕ):ℕ:=2^(i/192)
theorem dyadic_group_geometry (i:ℕ):
    groupCount i*groupLength i=2^i ∧ 0<meshSize i ∧ (meshSize i)^96≤groupLength i ∧
       (meshSize i)^96≤groupCount i ∧ ((meshSize i:ℕ):ℝ)^48≤√(groupLength i:ℝ) ∧
       exp (blockLog i) ≤ (2:ℝ)^25*(meshSize i:ℝ)^24:=by
  have K:0<meshSize i:=by unfold meshSize;positivity
  have L:(meshSize i)^96≤groupLength i:=by
    unfold meshSize groupLength;rw [←pow_mul];exact Nat.pow_le_pow_right (by decide) (by omega)
  have M:(meshSize i)^96≤groupCount i:=by
    unfold meshSize groupCount;rw [←pow_mul];exact Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨?_,K,L,M,?_,?_⟩
  · unfold groupCount groupLength;rw [←pow_add,Nat.sub_add_cancel (Nat.div_le_self _ _)]
  · apply Real.le_sqrt_of_sq_le
    rw [←pow_mul,show 48*2=96 by decide]
    exact_mod_cast L
  · have R:(i:ℝ)+1≤8*((25+i/192*24:ℕ):ℝ):=by
      exact_mod_cast (show i+1≤8*(25+i/192*24) by omega)
    have hlog:0≤log 2:=log_nonneg (by norm_num)
    calc exp (blockLog i) ≤ exp (((25+i/192*24:ℕ):ℝ)*log 2):=by
            apply exp_le_exp.mpr;unfold blockLog
            nlinarith only [mul_le_mul_of_nonneg_right R hlog]
         _ = (2:ℝ)^(25+i/192*24):=by rw [Real.exp_nat_mul,Real.exp_log (by norm_num:(0:ℝ)<2)]
         _ = _ :=by unfold meshSize;push_cast;rw [pow_add,pow_mul]

theorem mesh_exponential_little (c:ℕ):
    Tendsto (fun i:ℕ=>((i:ℝ)+1)^c / (meshSize i:ℝ)^2) atTop (𝓝 0):=by
  let m:=fun i:ℕ=>i/192
  have M:Tendsto m atTop atTop:=Nat.tendsto_div_const_atTop (by decide)
  have D:∀i:ℕ,(1:ℝ)/(meshSize i:ℝ)^2=(1/4:ℝ)^(m i):=by
    intro i
    unfold meshSize
    push_cast
    change 1/((2:ℝ)^(m i))^2 = (1/4:ℝ)^(m i)
    rw [←pow_mul,Nat.mul_comm, pow_mul]
    norm_num only [Nat.reducePow, Nat.cast_ofNat]
    rw [one_div,one_div,inv_pow]
  have major:Tendsto (fun i:ℕ=>(385:ℝ)^c*((m i:ℝ)^c*(1/4:ℝ)^(m i))) atTop (𝓝 0):=by
    have T:=(tendsto_pow_const_mul_const_pow_of_lt_one c (by norm_num : (0:ℝ)≤1/4) (by norm_num)).comp M
    simpa only [mul_zero,Function.comp_def] using (tendsto_const_nhds (x:=(385:ℝ)^c)).mul T
  apply squeeze_zero' (Eventually.of_forall (fun n=>by positivity)) _ major
  filter_upwards [M.eventually (eventually_ge_atTop 1)] with i hi
  have cap:i+1≤385*m i:=by dsimp only [m] at hi ⊢;omega
  have re:(i:ℝ)+1≤385*(m i:ℝ):=by exact_mod_cast cap
  rw [div_eq_mul_one_div,D]
  calc _ ≤ (385*(m i:ℝ))^c*(1/4:ℝ)^(m i):=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) re _) (by positivity)
       _ = _ :=by rw [mul_pow];ring
#print axioms dyadic_group_geometry
#print axioms mesh_exponential_little
end KiwiLean.R033
