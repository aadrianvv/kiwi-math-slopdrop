import KiwiLean.R007.MacroCompactMinimum
/-! An area-preserving Gaussian coordinate makes the paid two-bridge
acceptance kernel strictly positive for every finite incoming record.
No pointwise-in-rank union or compactness of the record law. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Macro
open Set ProbabilityTheory MeasureTheory Real
open scoped ENNReal NNReal

theorem positive_common_direction {Ω I:Type*} [MeasurableSpace Ω] [Nonempty I]
    (μ:Measure Ω) [NeZero μ] (base:Ω→I→ℝ) (slope:I→ℝ) (m:ℝ) (v:NNReal) (hv:v≠0)
    {κ:ℝ} (hp:0<κ) (lower:∀i,κ≤slope i)
    (bd:∀ω,BddBelow (range (base ω))) (level:ℝ):
    0<(μ.prod (gaussianReal m v)) {z|level < output base slope z.1 z.2}:=by
  let : (gaussianReal m v).IsOpenPosMeasure := (gaussianReal_absolutelyContinuous' m hv).isOpenPosMeasure
  refine pos_iff_ne_zero.mpr fun hz=>?_
  obtain ⟨ω,hω⟩:=(Measure.measure_ae_null_of_prod_null hz).exists
  obtain ⟨B,hB⟩:=bd ω
  let t:=max 0 ((level-B)/κ)
  have incl:Ioi t ⊆ (Prod.mk ω) ⁻¹' {z|level<output base slope z.1 z.2}:=by
    intro x hx
    have X:t<x:=hx
    have xp:0≤x:=(le_max_left _ _).trans X.le
    have xl:level-B<x*κ:=(div_lt_iff₀ hp).mp ((le_max_right _ _).trans_lt X)
    have h : B+x*κ≤output base slope ω x:=by
      apply le_ciInf
      intro i
      exact add_le_add (hB (mem_range_self i)) (mul_le_mul_of_nonneg_left (lower i) xp)
    change level<output base slope ω x
    linarith
  have P:=isOpen_Ioi.measure_pos (gaussianReal m v) (nonempty_Ioi (a:=t))
  exact ((P.trans_le (measure_mono incl)).ne') hω

theorem right_compact_support {Ω I:Type*} [MeasurableSpace Ω] [Nonempty I]
    (μ:Measure Ω) [NeZero μ] (base:Ω→I→ℝ) (rank:I→ℝ)
    {a c b:ℝ} (ha:0<a) (hc:0<c) (hcb:c<b) (lo:∀i,a≤rank i)
    (m:ℝ) (v:NNReal) (hv:v≠0) (bd:∀ω,BddBelow (range (base ω))) (level:ℝ):
    0<(μ.prod (gaussianReal m v)) {z|level<output base (fun i=>2*response c b (rank i)) z.1 z.2}:=by
  have K:=positive_uniform_response ha hc hcb
  exact positive_common_direction μ base _ m v hv (mul_pos (by norm_num : (0:ℝ)<2) K.1)
    (fun i=>mul_le_mul_of_nonneg_left (K.2 _ (lo i)) (by norm_num)) bd level

#print axioms positive_common_direction
#print axioms right_compact_support
end KiwiLean.R007.Macro

