import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
/-! Atomlessness at the macroscopic end after imposing final size
charges. An independent final *difference* coordinate shifts every
row and reversed-column readout in the same direction. This covers
a continuum of ranks; taking just pointwise diffuse marginals
would not suffice for their joint minimum. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Macro
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal

def variance (x:ℝ):ℝ:=(x/(2*sinh (x/2)))^2
def response (c b v:ℝ):ℝ:=∫x in c..b,min 1 (v/x)*variance x

theorem variance_pos {x:ℝ} (h:0<x):0<variance x :=
  sq_pos_of_pos (div_pos h (mul_pos (by norm_num) (Real.sinh_pos_iff.mpr (half_pos h))))

theorem variance_cont {c b:ℝ} (h:0<c):ContinuousOn variance (Icc c b) := by
  unfold variance
  apply ContinuousOn.pow
  apply continuousOn_id.div (continuousOn_const.mul ((Real.continuous_sinh.comp (continuous_id.div_const 2)).continuousOn))
  intro x hx
  exact (mul_pos (by norm_num) (Real.sinh_pos_iff.mpr (half_pos (h.trans_le hx.1)))).ne'

theorem positive_uniform_response {a c b:ℝ} (ha:0<a) (hc:0<c) (hcb:c<b) :
    let κ:=min 1 (a/b)*(∫x in c..b,variance x)
    0<κ ∧ ∀v:ℝ,a≤v→κ≤response c b v := by
  intro κ
  have B:0<b:=hc.trans hcb
  have C:=variance_cont (b:=b) hc
  have I:=C.intervalIntegrable_of_Icc (μ:=volume) hcb.le
  have P:0<∫x in c..b,variance x:=intervalIntegral.intervalIntegral_pos_of_pos_on I
    (fun x hx=>variance_pos (hc.trans hx.1)) hcb
  refine ⟨mul_pos (lt_min (by norm_num) (div_pos ha B)) P,?_⟩
  intro v hv
  change _≤∫x in c..b,min 1 (v/x)*variance x
  dsimp only [κ]
  rw [←intervalIntegral.integral_const_mul]
  have F:ContinuousOn (fun x:ℝ=>min 1 (v/x)*variance x) (Icc c b):=
    (continuousOn_const.inf (continuousOn_const.div continuousOn_id (fun _ hx=>(hc.trans_le hx.1).ne'))).mul C
  apply intervalIntegral.integral_mono_on hcb.le
    ((continuousOn_const.mul C).intervalIntegrable_of_Icc hcb.le) (F.intervalIntegrable_of_Icc hcb.le)
  intro x hx
  apply mul_le_mul_of_nonneg_right _ (variance_pos (hc.trans_le hx.1)).le
  exact min_le_min_left _ ((div_le_div_of_nonneg_left ha.le (hc.trans_le hx.1) hx.2).trans
    (div_le_div_of_nonneg_right hv (hc.trans_le hx.1).le))

def output {Ω I:Type*} (base:Ω→I→ℝ) (slope:I→ℝ) (ω:Ω) (s:ℝ):ℝ:=
  ⨅i:I,base ω i+s*slope i

theorem strict_minimum {Ω I:Type*} [Nonempty I] (base:Ω→I→ℝ) (slope:I→ℝ)
    {κ:ℝ} (hp:0<κ) (lower:∀i,κ≤slope i) (ω:Ω)
    (bound:∀s:ℝ,BddBelow (range fun i=>base ω i+s*slope i)):StrictMono (output base slope ω) := by
  intro u v huv
  have H:output base slope ω u+(v-u)*κ ≤ output base slope ω v:=by
    apply le_ciInf
    intro i
    have X:=ciInf_le (bound u) i
    change output base slope ω u ≤ base ω i+u*slope i at X
    have Y:=mul_le_mul_of_nonneg_left (lower i) (sub_nonneg.mpr huv.le)
    linarith only [X,Y]
  linarith only [H,mul_pos (sub_pos.mpr huv) hp]

theorem gaussian_minimum_atomless {Ω I:Type*} [MeasurableSpace Ω] [Nonempty I]
    (μ:Measure Ω) (base:Ω→I→ℝ) (slope:I→ℝ) (m:ℝ) (v:NNReal) (hv:v≠0)
    {κ:ℝ} (hp:0<κ) (lower:∀i,κ≤slope i)
    (bd:∀ω s,BddBelow (range fun i=>base ω i+s*slope i))
    (meas:Measurable (fun z:Ω×ℝ=>output base slope z.1 z.2)) (level:ℝ):
    (μ.prod (gaussianReal m v)) {z|output base slope z.1 z.2=level}=0 := by
  let : NullSingletonClass (gaussianReal m v):=nullSingletonClass_gaussianReal hv
  apply Measure.measure_prod_null_of_ae_null (meas (measurableSet_singleton level))
  exact ae_of_all _ fun ω=>Set.Subsingleton.measure_zero
    (fun x hx y hy => (strict_minimum base slope hp lower ω (bd ω)).injective
      ((show output base slope ω x=level from hx).trans (show output base slope ω y=level from hy).symm)) _

/-- All macro comparison ranks, even those exceeding one of the
other process's interior compact ranks, share a positive response to
the final independent area-preserving direction. The row on the
other side of each difference moves oppositely: the factor is 2. -/
theorem right_compact_atomless {Ω I:Type*} [MeasurableSpace Ω] [Nonempty I]
    (μ:Measure Ω) (base:Ω→I→ℝ) (rank:I→ℝ) {a c b:ℝ} (ha:0<a) (hc:0<c) (hcb:c<b)
    (lo:∀i,a≤rank i) (m:ℝ) (v:NNReal) (hv:v≠0)
    (bd:∀ω s,BddBelow (range fun i=>base ω i+s*(2*response c b (rank i))))
    (meas:Measurable (fun z:Ω×ℝ=>output base (fun i=>2*response c b (rank i)) z.1 z.2))
    (level:ℝ):
    (μ.prod (gaussianReal m v)) {z|output base (fun i=>2*response c b (rank i)) z.1 z.2=level}=0 := by
  have K:=positive_uniform_response ha hc hcb
  apply gaussian_minimum_atomless μ base _ m v hv (mul_pos (by norm_num:0<(2:ℝ)) K.1) _ bd meas level
  exact fun i=>mul_le_mul_of_nonneg_left (K.2 (rank i) (lo i)) (by norm_num)

#print axioms positive_uniform_response
#print axioms right_compact_atomless
end KiwiLean.R007.Macro

