import KiwiLean.R007.DurfeeDensityLimit
import KiwiLean.R007.GeometricSide
import KiwiLean.R007.BoltzmannFibers
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
/-! An actual observable of the integer Durfee side, integrated
against the original untruncated Boltzmann distribution. Its
dequantized representation is exact, including the side-zero cell. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.SideCLT
open MeasureTheory ProbabilityTheory Filter Real Finset Set
open scoped ENNReal Topology

def indexedSide (M x:ℝ):ℕ:=⌊(x+b*sqrt M)*sqrt M⌋₊
theorem indexedSide_meas (M:ℝ):Measurable (indexedSide M):=by
  unfold indexedSide;fun_prop

theorem indexedSide_loc (M:ℕ→ℝ)(P:∀n,0<M n)(lim:Tendsto M atTop atTop)(x:ℝ):
    Tendsto (fun n=>loc (M n) (indexedSide (M n) x)) atTop (𝓝 x):=by
  let s n:=sqrt (M n)
  have st:Tendsto s atTop atTop:=Real.tendsto_sqrt_atTop.comp lim
  have sp(n):0<s n:=Real.sqrt_pos.mpr (P n)
  have bp:0<b:=Real.log_pos (by norm_num)
  have inv:Tendsto (fun n=>1/s n) atTop (𝓝 0):=tendsto_const_nhds.div_atTop st
  apply tends_of_error inv;filter_upwards [st.eventually_ge_atTop ((-x)/b)] with n hn
  have hh:= (div_le_iff₀ bp).mp hn
  let y:=(x+b*s n)*s n
  have nonneg:0≤y:=mul_nonneg (by linarith only [hh]) (sp n).le
  have h1:((indexedSide (M n) x):ℝ)≤y:=Nat.floor_le nonneg
  have h2:y<((indexedSide (M n) x):ℝ)+1:=Nat.lt_floor_add_one _
  have ss:(s n)^2=M n:=Real.sq_sqrt (P n).le
  have e:loc (M n) (indexedSide (M n) x)-x=
       (((indexedSide (M n) x):ℝ)-y)/s n:=by
    unfold loc;dsimp only [y];change (((indexedSide (M n) x):ℝ)-M n*b)/s n-x=_
    rw [←ss];field_simp [(sp n).ne'];ring
  rw [e,abs_div,abs_of_pos (sp n)]
  exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith only [h2],by linarith only [h1]⟩) (sp n).le

theorem dequantized_test_integral {M:ℝ}(p:0<M)(F:ℕ→ℝ)(hp:∀d,0≤F d){C:ℝ}(cap:∀d,F d≤C):
    (∫x:ℝ,dequantized M p x*F (indexedSide M x))=∑'d:ℕ,(sideLaw (expTilt M p)).real {d}*F d:=by
  let s:=sqrt M;let q:=expTilt M p
  let w:=fun d:ℕ=>(sideLaw q).real {d}
  let a:=fun d:ℕ=>w d*F d
  let f:=fun x:ℝ=>(Ici (0:ℝ)).indicator (fun z:ℝ=>s*a ⌊z*s⌋₊) x
  have sp:0<s:=Real.sqrt_pos.mpr p
  have hw:Summable w:=by
    simp only [w,sideLaw_atom];exact (sideWeight_summable q).div_const _
  have ha:Summable a:=Summable.of_nonneg_of_le (fun d=>mul_nonneg measureReal_nonneg (hp d))
    (fun d=>mul_le_mul_of_nonneg_left (cap d) measureReal_nonneg) (hw.mul_right C)
  have e(x:ℝ):dequantized M p x*F (indexedSide M x)=f (x+b*s):=by
    by_cases h:x+b*s∈Ici (0:ℝ)
    · unfold dequantized f;rw [indicator_of_mem h,indicator_of_mem h];exact mul_assoc s (w (indexedSide M x)) (F (indexedSide M x))
    · unfold dequantized f;rw [indicator_of_notMem h,indicator_of_notMem h,zero_mul]
  simp_rw [e];rw [integral_add_right_eq_self]
  have z:=positive_step_integral sp (fun d=>s*a d)
    (fun d=>mul_nonneg sp.le (mul_nonneg measureReal_nonneg (hp d))) (ha.mul_left s)
  change (∫x:ℝ,f x)=∑'d,a d
  exact z.trans (by rw [tsum_mul_left,mul_div_cancel_left₀ _ sp.ne'])

theorem original_side_size_mixture (q:Tilt)(n:ℕ):
    (boltzLaw q).real (atArea n)=∑'d:ℕ,(sideLaw q).real {d}*(pairLaw q d).real (sizeFiber n d):=by
  let E:=atArea n
  have Z(d:ℕ):atSide q d E=(pairLaw q d) (sizeFiber n d):=by
    rw [atSide,Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete];rfl
  have H (d:ℕ):ENNReal.ofReal (sideWeight q d)*(atSide q d E)≠∞:=by
    rw [Z];exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  change (boltzLaw q E).toReal=_
  rw [boltzLaw,Measure.smul_apply,smul_eq_mul,boltzWeight,Measure.sum_apply _ MeasurableSet.of_discrete]
  simp only [Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_ofReal (normalizer_pos _).le]
  rw [ENNReal.tsum_toReal_eq (fun d=>H d),←tsum_mul_left]
  apply tsum_congr;intro d
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (sideWeight_pos _ _).le,Z,sideLaw_atom]
  change _=_*((pairLaw q d) (sizeFiber n d)).toReal
  ring

#print axioms original_side_size_mixture
end KiwiLean.R007.SideCLT
