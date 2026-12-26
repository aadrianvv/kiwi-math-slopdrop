import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
/-! An actual jointly measurable occupation clock, valid for any jointly
measurable bounded observation and every physical horizon. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set MeasureTheory Real
open scoped ENNReal Interval

def inspectionClock {Ω:Type*} (q:ℝ→Ω→ℝ) (s:ℝ)(ω:Ω):ℝ:=∫u in Ioc (0:ℝ) s,q u ω

theorem inspectionClock_measurable {Ω:Type*} [MeasurableSpace Ω] (q:ℝ→Ω→ℝ)
    (qm:Measurable (Function.uncurry q)) : Measurable (Function.uncurry (inspectionClock q)):=by
  classical
  let W:Set (ℝ×(ℝ×Ω)):= {z|0<z.1 ∧ z.1≤z.2.1}
  have wm:MeasurableSet W:=(measurableSet_lt measurable_const measurable_fst).inter
    (measurableSet_le measurable_fst (measurable_fst.comp measurable_snd))
  let G:=W.indicator (fun z:ℝ×(ℝ×Ω)=>q z.1 z.2.2)
  have gr:Measurable G:=(qm.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))).indicator wm
  have int:=gr.stronglyMeasurable.integral_prod_left' (μ:=volume) |>.measurable
  convert int using 1
  funext z
  change (∫u in Ioc (0:ℝ) z.1,q u z.2)=∫u,G (u,z)
  rw [←integral_indicator measurableSet_Ioc]
  exact integral_congr_ae (Filter.Eventually.of_forall (fun u=>by
    change (Ioc (0:ℝ) z.1).indicator (fun u=>q u z.2) u =
      W.indicator (fun p:ℝ×(ℝ×Ω)=>q p.1 p.2.2) (u,z)
    by_cases inside:u∈Ioc (0:ℝ) z.1
    · simp only [indicator_of_mem inside,indicator_of_mem (show (u,z)∈W from inside)]
    · simp only [indicator_of_notMem inside,indicator_of_notMem (show (u,z)∉W from inside)]))

theorem inspectionClock_nonneg {Ω:Type*} (q:ℝ→Ω→ℝ) (qn:∀s ω,0≤q s ω) (s:ℝ) (ω:Ω) :
    0 ≤ inspectionClock q s ω := integral_nonneg (fun u=>qn u ω)

theorem inspectionClock_interval {Ω:Type*} (q:ℝ→Ω→ℝ) {s:ℝ} (sp:0≤s) (ω:Ω):
    (∫u in (0:ℝ)..s,q u ω)=inspectionClock q s ω:=intervalIntegral.integral_of_le sp

theorem inspectionClock_open_set {Ω M:Type*} [TopologicalSpace M] {s:ℝ} 
    (X:Ω→ℝ→M) (cont:∀ω,Continuous (X ω)) (U:Set M) (op:IsOpen U) (ω:Ω) :
    inspectionClock (fun t w=>U.indicator (fun _:M=>(1:ℝ)) (X w t)) s ω=
      volume.real (Icc (0:ℝ) s ∩ X ω ⁻¹' U) := by
  let W:=X ω ⁻¹' U
  have wm:MeasurableSet W:=(op.preimage (cont ω)).measurableSet
  have same:(fun u=>U.indicator (fun _:M=>(1:ℝ)) (X ω u))=W.indicator (fun _=>(1:ℝ)):=by
    funext u
    by_cases h:X ω u∈U
    · simp [W,h]
    · simp [W,h]
  rw [inspectionClock,same,integral_indicator wm,Measure.restrict_restrict wm,setIntegral_const,smul_eq_mul,mul_one]
  rw [inter_comm W]
  apply measureReal_congr
  filter_upwards [Ioc_ae_eq_Icc (a:=(0:ℝ)) (b:=s) (μ:=volume)] with x hx
  change (x∈Ioc (0:ℝ) s ∧ x∈W)=(x∈Icc (0:ℝ) s ∧ x∈W)
  rw [show (x∈Ioc (0:ℝ) s)=(x∈Icc (0:ℝ) s) from hx]

#print axioms inspectionClock_measurable
#print axioms inspectionClock_open_set
end KiwiLean.S0003
