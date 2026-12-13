import KiwiLean.P4a.MovingExtend
import KiwiLean.P4a.MovingTerminal
import KiwiLean.P4a.PricePairing

/-! Operators on the negative states, regarded as operators on the whole
state space. At duration zero it is the negative-state projection, not
the identity on the whole space. -/
namespace KiwiLean.P4a.Moving
open Filter MeasureTheory Measure Set
open scoped ENNReal RealInnerProductSpace
noncomputable section

variable {E : Type} [MeasurableSpace E] {μ : Measure E} {D : Set E}

def inflate (hd : MeasurableSet D)
    (T : Lp ℝ 2 (μ.restrict D) →L[ℝ] Lp ℝ 2 (μ.restrict D)) :
    Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  (extend hd).toContinuousLinearMap.comp (T.comp (trim D))

def project (hd : MeasurableSet D) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  (extend hd).toContinuousLinearMap.comp (trim D)

lemma project_apply (hd : MeasurableSet D) (v : Lp ℝ 2 μ) :
    project hd v = mask hd v := by
  change extend hd (trim D v) = _
  apply Lp.ext
  filter_upwards [extend_ae hd (trim D v),(ae_restrict_iff' hd).mp (trim_ae D v),
    mask_ae hd v] with x he ht hm
  rw [he,hm]
  by_cases hx : x ∈ D
  · rw [indicator_of_mem hx,indicator_of_mem hx,ht hx]
  rw [indicator_of_notMem hx,indicator_of_notMem hx]

lemma trim_terminalOne [IsFiniteMeasure μ] (D : Set E) :
    trim D (terminalOne μ) = terminalOne (μ.restrict D) := by
  apply Lp.ext
  filter_upwards [trim_ae D (terminalOne μ),ae_restrict_of_ae (terminalOne_ae μ),
    terminalOne_ae (μ.restrict D)] with x he ht hm
  rw [he,ht,hm]

lemma adjoint_project (hd : MeasurableSet D) (v : Lp ℝ 2 (μ.restrict D)) (w : Lp ℝ 2 μ) :
    ⟪extend hd v,project hd w⟫ = ⟪extend hd v,w⟫ := by
  change ⟪extend hd v,extend hd (trim D w)⟫ = _
  rw [extend_inner,trim_extend,extend_inner]

lemma adjoint_inflate (hd : MeasurableSet D)
    {T : Lp ℝ 2 (μ.restrict D) →L[ℝ] Lp ℝ 2 (μ.restrict D)}
    {v : Lp ℝ 2 (μ.restrict D)} {u : ℝ} (h : ∀ w, ⟪v,T w⟫ = u*⟪v,w⟫)
    (w : Lp ℝ 2 μ) : ⟪extend hd v,inflate hd T w⟫ = u * ⟪extend hd v,w⟫ := by
  change ⟪extend hd v,extend hd (T (trim D w))⟫ = _
  rw [extend_inner,trim_extend,h,extend_inner]

#print axioms project_apply
#print axioms adjoint_project
#print axioms adjoint_inflate
end
end KiwiLean.P4a.Moving
