import KiwiLean.R007.MacroCompactMinimum
import KiwiLean.P4a.ScalarConcentration
/-! Strengthen the existing joint macro-minimum atomlessness to a linear
strip price and a strictly positive acceptance tail for EVERY fixed early
record and pinned charge. This explicitly makes no independence assumption
between row/column tests themselves. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Macro
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a
open scoped ENNReal

theorem minimum_rise {Ω I:Type*} [Nonempty I] (base:Ω→I→ℝ) (slope:I→ℝ)
    {κ:ℝ}(lower:∀i,κ≤slope i)(w:Ω)(bd:∀s:ℝ,BddBelow (range fun i=>base w i+s*slope i))
    {u v:ℝ}(ord:u≤v):output base slope w u+(v-u)*κ≤output base slope w v:=by
  apply le_ciInf;intro i
  have H:=ciInf_le (bd u) i
  change output base slope w u≤base w i+u*slope i at H
  have G:=mul_le_mul_of_nonneg_left (lower i) (sub_nonneg.mpr ord)
  linarith only [H,G]

theorem pinned_minimum_strip {Ω I:Type*} [Nonempty I] (base:Ω→I→ℝ) (slope:I→ℝ)
    {κ:ℝ}(hp:0<κ)(lower:∀i,κ≤slope i)(w:Ω)
    (bd:∀s:ℝ,BddBelow (range fun i=>base w i+s*slope i)) (z:ℝ){ε:ℝ}(ep:0≤ε):
    (gaussianReal 0 1).real {s:ℝ|abs (output base slope w s-z)≤ε}≤2*ε/κ:=by
  apply standard_diameter (by positivity);intro u hu v hv uv
  change abs (output base slope w u-z)≤ε at hu
  change abs (output base slope w v-z)≤ε at hv
  apply (le_div_iff₀ hp).2
  linarith only [(abs_le.mp hu).1,(abs_le.mp hv).2,minimum_rise base slope lower w bd uv]

theorem pinned_minimum_positive {Ω I:Type*} [Nonempty I] (base:Ω→I→ℝ) (slope:I→ℝ)
    {κ:ℝ}(hp:0<κ)(lower:∀i,κ≤slope i)(w:Ω)
    (bd:∀s:ℝ,BddBelow (range fun i=>base w i+s*slope i)) (z:ℝ):
    0<(gaussianReal 0 1) {s:ℝ|z≤output base slope w s}:=by
  let c:=max 0 ((z-output base slope w 0)/κ)
  let _: (gaussianReal 0 1).IsOpenPosMeasure := (gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure
  have pos:0<(gaussianReal 0 1) (Ioi c):=isOpen_Ioi.measure_pos _ (nonempty_Ioi)
  apply pos.trans_le (measure_mono ?_);intro s hs
  have h:c<s:=hs
  have s0:0≤s:=(le_max_left _ _).trans h.le
  have V: z-output base slope w 0≤s*κ:=(div_le_iff₀ hp).mp ((le_max_right _ _).trans h.le)
  have G:=minimum_rise base slope lower w bd s0
  change z≤output base slope w s
  rw [sub_zero] at G
  linarith only [V,G]

#print axioms pinned_minimum_strip
#print axioms pinned_minimum_positive
end KiwiLean.R007.Macro
