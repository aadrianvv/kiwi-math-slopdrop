import KiwiLean.R007.TruncatedCovariance
import Mathlib.MeasureTheory.Function.L2Space

/-! The finite and stationary reference fields are represented in the
same real L² driving space. The removed endpoint noises have disjoint
supports and are orthogonal to the entire interior noise. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Real MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace
abbrev Driving := Lp ℝ 2 (volume:Measure ℝ)

theorem load_mem (t:ℝ) : MemLp (fun x:ℝ=>cusp (x-t)) 2 volume := by
  apply (memLp_two_iff_integrable_sq (cusp_continuous.comp (continuous_id.sub continuous_const)).aestronglyMeasurable).2
  apply Integrable.of_integral_ne_zero
  have K:=translates_integral t t
  simpa [pow_two,covariance] using K.trans_ne (by simp [covariance])

def load (t:ℝ) : Driving := (load_mem t).toLp _
def localLoad (S:Set ℝ) (hS:MeasurableSet S) (t:ℝ) : Driving :=
  ((load_mem t).indicator hS.nullMeasurableSet).toLp _
theorem load_ae (t:ℝ) : ⇑(load t)=ᵐ[volume] fun x:ℝ=>cusp (x-t) := MemLp.coeFn_toLp _
theorem localLoad_ae (S:Set ℝ) (hS:MeasurableSet S) (t:ℝ) :
    ⇑(localLoad S hS t)=ᵐ[volume] S.indicator (fun x:ℝ=>cusp (x-t)) := MemLp.coeFn_toLp _

theorem load_inner (s t:ℝ) : ⟪load s,load t⟫=covariance (t-s) := by
  rw [L2.inner_def,← translates_integral s t]
  apply integral_congr_ae
  filter_upwards [load_ae s,load_ae t] with x hx hy
  rw [hx,hy,Real.inner_apply,mul_comm]

theorem localLoad_orthogonal (S T : Set ℝ) (hs : MeasurableSet S) (ht : MeasurableSet T)
    (dis : Disjoint S T) (s t:ℝ) : ⟪localLoad S hs s,localLoad T ht t⟫=0 := by
  rw [L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [localLoad_ae S hs s,localLoad_ae T ht t] with x hx hy
  rw [hx,hy,Real.inner_apply]
  by_cases a:x∈S
  · have b:x∉T:=fun h=>Set.disjoint_left.mp dis a h
    simp [b]
  · simp [a]

def beginNoise : Driving := localLoad (Iic 0) measurableSet_Iic 0
def endNoise (T:ℝ) : Driving := localLoad (Ioi T) measurableSet_Ioi T
def interior (T t:ℝ) : Driving := localLoad (Ioc 0 T) measurableSet_Ioc t

/-- Literal orthogonal decomposition: no conditioning on a probability-zero
event and no replacement of the actual finite-interval white noise. -/
theorem load_split {T t:ℝ} (ht:t∈Icc 0 T) :
    load t=interior T t + exp (-t/2) • beginNoise + exp (-(T-t)/2) • endNoise T := by
  let I:=interior T t
  let a:=exp (-t/2)
  let b:=exp (-(T-t)/2)
  apply Lp.ext
  filter_upwards [load_ae t,localLoad_ae _ measurableSet_Ioc t,localLoad_ae _ measurableSet_Iic 0,
    localLoad_ae _ measurableSet_Ioi T,Lp.coeFn_smul a beginNoise,Lp.coeFn_smul b (endNoise T),
    Lp.coeFn_add I (a • beginNoise),Lp.coeFn_add (I+a • beginNoise) (b • endNoise T)] with x full mid first last p q r v
  change _=((I+a • beginNoise)+b • endNoise T) x
  rw [full,v]
  change _=(I+a • beginNoise) x+(b • endNoise T) x
  rw [r,q]
  change _=(I x+(a • beginNoise) x)+b*(endNoise T x)
  rw [p]
  change _=(localLoad (Ioc 0 T) _ t x+a*(localLoad (Iic 0) _ 0 x))+b*(localLoad (Ioi T) _ T x)
  rw [mid,first,last]
  by_cases h0:x≤0
  · have hnot:x∉Ioc 0 T:=fun h=>h.1.not_ge h0
    have hr:x∉Ioi T:=not_lt.mpr (h0.trans (ht.1.trans ht.2))
    simp [hnot,hr,show x∈Iic 0 from h0,a,b,before_factor ht.1 h0]
  · by_cases hT:x≤T
    · have hI : x∈Ioc 0 T:=⟨lt_of_not_ge h0,hT⟩
      simp [hI,show x∉Iic 0 from h0,show x∉Ioi T from not_lt.mpr hT]
    · have hI : x∉Ioc 0 T:=fun h=>hT h.2
      have hr : x∈Ioi T:=lt_of_not_ge hT
      simp [hI,show x∉Iic 0 from h0,hr,b,after_factor ht.2 hr.le]

#print axioms load_inner
#print axioms localLoad_orthogonal
#print axioms load_split
end KiwiLean.R007.Gaussian
