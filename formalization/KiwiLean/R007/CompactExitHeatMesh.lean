import KiwiLean.R007.EndpointNoiseRotation
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
/-! Genuine continuum exit kernel on a compact physical scale. For a moving
positive modal temperature ratio and an arbitrary convergent sequence of cuts,
the true stepwise heat/rotation/cap profiles converge in squared white-noise
energy. No subsequence in the last dyadic scale is involved.  Clips are
identity on every actual positive letter having temperature at most one. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.R007.BlockFourier
open scoped ENNReal Topology

def unitClip (x:ℝ):ℝ:=max 0 (min 1 x)
def heatClip (h:ℝ):ℝ:=max 0 (min 2 (cellSD h))
def exitAmplitude (reserve:Bool)(z:ℝ):ℝ:=if reserve then unitClip z else keepGain (unitClip z)
def exitKernel (reserve:Bool)(theta x z:ℝ):ℝ:=unitClip (x/z)*heatClip (theta*z)*exitAmplitude reserve z
def exitMesh (N:ℕ)(v:ℝ):ℝ:=(⌊v*(N:ℝ)⌋₊:ℝ)/N

theorem compact_exit_exact_letter {h z x:ℝ}(hp:0<h)(h1:h≤1)(zp:0<z)(z1:z≤1)(x0:0≤x)
    (reserve:Bool):exitKernel reserve (h/z) x z=
    min 1 (x/z)*cellSD h*(if reserve then z else Real.sqrt (1-z^2)):=by
  have c0:=cell_sd_positive hp
  have c2:cellSD h≤2:=by
    have H:=cell_sd_cost hp h1
    linarith only [(le_abs_self (cellSD h-1)).trans H,h1]
  unfold exitKernel exitAmplitude heatClip unitClip keepGain
  rw [div_mul_cancel₀ _ zp.ne',min_eq_right c2,max_eq_right c0.le,min_eq_right z1,
    max_eq_right zp.le,max_eq_right (le_min zero_le_one (div_nonneg x0 zp.le))]

theorem exitKernel_bound (reserve:Bool)(a x z:ℝ):0≤exitKernel reserve a x z ∧ exitKernel reserve a x z≤2:=by
  have clip(v:ℝ):0≤unitClip v ∧ unitClip v≤1:=⟨le_max_left ..,max_le zero_le_one (min_le_left ..)⟩
  have heat(v:ℝ):0≤heatClip v ∧ heatClip v≤2:=⟨le_max_left ..,max_le (by norm_num) (min_le_left ..)⟩
  have amp:0≤exitAmplitude reserve z ∧ exitAmplitude reserve z≤1:=by
    cases reserve with
    | false=>exact ⟨(keep_gain_facts (clip z).1 (clip z).2).2.1,(keep_gain_facts (clip z).1 (clip z).2).2.2.1⟩
    | true=>exact clip z
  change 0≤unitClip (x/z)*heatClip (a*z)*exitAmplitude reserve z ∧
    unitClip (x/z)*heatClip (a*z)*exitAmplitude reserve z≤2
  have B:unitClip (x/z)*heatClip (a*z)≤1*2:=
    mul_le_mul (clip _).2 (heat _).2 (heat _).1 zero_le_one
  have C:=mul_le_mul_of_nonneg_left amp.2 (mul_nonneg (clip (x/z)).1 (heat (a*z)).1)
  exact ⟨mul_nonneg (mul_nonneg (clip _).1 (heat _).1) amp.1,
       (by simpa only [mul_one,one_mul] using C.trans (by simpa only [mul_one,one_mul] using B))⟩

theorem moving_exitKernel {a x z:ℝ}(ap:0<a)(zp:0<z)(reserve:Bool){α β γ:ℕ→ℝ}
    (la:Tendsto α atTop (𝓝 a))(lx:Tendsto β atTop (𝓝 x))(lz:Tendsto γ atTop (𝓝 z)):
    Tendsto (fun n=>exitKernel reserve (α n) (β n) (γ n)) atTop (𝓝 (exitKernel reserve a x z)):=by
  have heat:ContinuousAt cellSD (a*z):=by
    unfold cellSD
    apply ContinuousAt.mul
    · exact continuousAt_id.div (continuousAt_const.sub (show ContinuousAt (fun h : ℝ => Real.exp (-h)) (a*z) by fun_prop))
        (sub_ne_zero.mpr (ne_of_gt (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos ap zp)))))
    · fun_prop
  have hc:Continuous unitClip:=by unfold unitClip;fun_prop
  have amp:Continuous (exitAmplitude reserve):=by
    cases reserve with
    | false =>
      change Continuous (fun z : ℝ => Real.sqrt (1 - (unitClip z)^2))
      exact Real.continuous_sqrt.comp (continuous_const.sub (hc.pow 2))
    | true => exact hc
  exact ((hc.continuousAt.tendsto.comp (lx.div lz zp.ne')).mul
    (tendsto_const_nhds.max (tendsto_const_nhds.min (heat.tendsto.comp (la.mul lz))))).mul
    (amp.continuousAt.tendsto.comp lz)

theorem measurable_exitKernel (reserve:Bool)(c t:ℝ):Measurable (exitKernel reserve c t):=by
  cases reserve with
  | false =>
    change Measurable (fun z:ℝ=>unitClip (t/z)*heatClip (c*z)*keepGain (unitClip z))
    unfold unitClip heatClip keepGain cellSD
    fun_prop
  | true =>
    change Measurable (fun z:ℝ=>unitClip (t/z)*heatClip (c*z)*unitClip z)
    unfold unitClip heatClip cellSD
    fun_prop

theorem true_exit_energy_limit {a x ε:ℝ}(ap:0<a)(ep:0<ε)(reserve:Bool)
    {α β:ℕ→ℝ}{N:ℕ→ℕ}(la:Tendsto α atTop (𝓝 a))(lx:Tendsto β atTop (𝓝 x))
    (large:Tendsto N atTop atTop):
    Tendsto (fun n=>∫v in Icc ε 1,(exitKernel reserve (α n) (β n) (exitMesh (N n) v)-exitKernel reserve a x v)^2)
      atTop (𝓝 0):=by
  let G:=fun (n:ℕ)(v:ℝ)=>(exitKernel reserve (α n) (β n) (exitMesh (N n) v)-exitKernel reserve a x v)^2
  have ke (c t:ℝ):Measurable (exitKernel reserve c t):=measurable_exitKernel reserve c t
  have mg(n:ℕ):Measurable (G n):=by
    have cast:Measurable (fun k:ℕ=>(k:ℝ)):=measurable_of_countable _
    have fl:Measurable (fun v:ℝ=>⌊v*(N n:ℝ)⌋₊):=Nat.measurable_floor.comp (measurable_id.mul_const _)
    have mesh:Measurable (exitMesh (N n)):=(cast.comp fl).div_const _
    exact (((ke _ _).comp mesh).sub (ke _ _)).pow_const 2
  have hlim:∀ᵐv ∂(volume.restrict (Icc ε 1)),Tendsto (fun n=>G n v) atTop (𝓝 (0:ℝ)):=by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=ε) (b:=1))] with v hv
    have vp:=ep.trans_le hv.1
    have tz:Tendsto (fun n=>exitMesh (N n) v) atTop (𝓝 v):=
      (tendsto_nat_floor_mul_div_atTop vp.le).comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp large)
    simpa only [G,sub_self,zero_pow (by decide : 2≠0)] using ((moving_exitKernel ap vp reserve la lx tz).sub_const (exitKernel reserve a x v)).pow 2
  have H:=tendsto_integral_of_dominated_convergence (μ:=volume.restrict (Icc ε 1))
    (f:=fun _:ℝ=>(0:ℝ)) (fun _:ℝ=>(4:ℝ)) (fun n=>(mg n).aestronglyMeasurable) (integrable_const _)
    (fun n=>ae_of_all _ (fun v=>by
       have h:=exitKernel_bound reserve (α n) (β n) (exitMesh (N n) v)
       have k:=exitKernel_bound reserve a x v
       change ‖(_-_)^2‖≤(4:ℝ)
       rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
       rw [←sq_abs]
       have E:= (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ)≤2)).mpr
         (abs_le.mpr ⟨by linarith only [h.1,k.2],by linarith only [h.2,k.1]⟩ : |exitKernel reserve (α n) (β n) (exitMesh (N n) v)-exitKernel reserve a x v|≤2)
       simpa only [sq_abs] using E.trans_eq (by norm_num))) hlim
  simpa only [integral_zero] using H
#print axioms true_exit_energy_limit
end KiwiLean.R007.Gaussian
