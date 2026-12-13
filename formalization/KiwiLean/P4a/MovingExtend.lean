import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-! The canonical embedding of L² on a measurable subset is an
isometry; its left inverse is ordinary restriction. -/
namespace KiwiLean.P4a.Moving
open Filter MeasureTheory Measure Set
open scoped ENNReal RealInnerProductSpace
noncomputable section

variable {E : Type} [MeasurableSpace E] {μ : Measure E} {D : Set E}

private def injectVec (hd : MeasurableSet D) (v : Lp ℝ 2 (μ.restrict D)) : Lp ℝ 2 μ :=
  ((memLp_indicator_iff_restrict hd.nullMeasurableSet).mpr (Lp.memLp v)).toLp _

private lemma injectVec_ae (hd : MeasurableSet D) (v : Lp ℝ 2 (μ.restrict D)) :
    ⇑(injectVec hd v) =ᵐ[μ] D.indicator v :=
  ((memLp_indicator_iff_restrict hd.nullMeasurableSet).mpr (Lp.memLp v)).coeFn_toLp

def extend (hd : MeasurableSet D) : Lp ℝ 2 (μ.restrict D) →ₗᵢ[ℝ] Lp ℝ 2 μ where
  toFun := injectVec hd
  map_add' u v := by
    apply Lp.ext
    filter_upwards [injectVec_ae hd (u+v),injectVec_ae hd u,injectVec_ae hd v,
      Lp.coeFn_add (injectVec hd u) (injectVec hd v),
      (ae_restrict_iff' hd).mp (Lp.coeFn_add u v)] with x he hu hv ha hw
    rw [ha,Pi.add_apply,he,hu,hv]
    by_cases h : x ∈ D
    · rw [indicator_of_mem h,indicator_of_mem h,indicator_of_mem h,hw h,Pi.add_apply]
    rw [indicator_of_notMem h,indicator_of_notMem h,indicator_of_notMem h,add_zero]
  map_smul' c v := by
    apply Lp.ext
    filter_upwards [injectVec_ae hd (c • v),injectVec_ae hd v,
      Lp.coeFn_smul c (injectVec hd v),(ae_restrict_iff' hd).mp (Lp.coeFn_smul c v)]
      with x he hv ha hw
    rw [RingHom.id_apply,ha,Pi.smul_apply,he,hv]
    by_cases h : x ∈ D
    · rw [indicator_of_mem h,indicator_of_mem h,hw h,Pi.smul_apply]
    rw [indicator_of_notMem h,indicator_of_notMem h,smul_zero]
  norm_map' v := by
    change ‖injectVec hd v‖ = ‖v‖
    rw [Lp.norm_def,eLpNorm_congr_ae (injectVec_ae hd v),
      eLpNorm_indicator_eq_eLpNorm_restrict hd.nullMeasurableSet,← Lp.norm_def]

theorem extend_ae (hd : MeasurableSet D) (v : Lp ℝ 2 (μ.restrict D)) :
    ⇑(extend hd v) =ᵐ[μ] D.indicator v := injectVec_ae hd v

private def trimLin (D : Set E) : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 (μ.restrict D) where
  toFun v := ((Lp.memLp v).restrict D).toLp _
  map_add' u v := by
    rw [← MemLp.toLp_add]
    apply Lp.ext
    refine (MemLp.coeFn_toLp _).trans (EventuallyEq.trans ?_ (MemLp.coeFn_toLp _).symm)
    exact ae_restrict_of_ae (Lp.coeFn_add u v)
  map_smul' c v := by
    rw [RingHom.id_apply,← MemLp.toLp_const_smul]
    apply Lp.ext
    refine (MemLp.coeFn_toLp _).trans (EventuallyEq.trans ?_ (MemLp.coeFn_toLp _).symm)
    exact ae_restrict_of_ae (Lp.coeFn_smul c v)

private lemma trimLin_bound (D : Set E) (v : Lp ℝ 2 μ) :
    ‖trimLin D v‖ ≤ 1 * ‖v‖ := by
  change ‖((Lp.memLp v).restrict D).toLp _‖ ≤ _
  rw [Lp.norm_toLp,one_mul,Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.memLp v).eLpNorm_ne_top (eLpNorm_mono_measure _ restrict_le_self)

def trim (D : Set E) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 (μ.restrict D) :=
  (trimLin D).mkContinuous 1 (trimLin_bound D)

theorem trim_ae (D : Set E) (v : Lp ℝ 2 μ) :
    ⇑(trim D v) =ᵐ[μ.restrict D] v := ((Lp.memLp v).restrict D).coeFn_toLp

theorem trim_bound (D : Set E) : ‖trim (μ := μ) D‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem trim_extend (hd : MeasurableSet D) (v : Lp ℝ 2 (μ.restrict D)) :
    trim D (extend hd v) = v := by
  apply Lp.ext
  filter_upwards [trim_ae D (extend hd v),ae_restrict_of_ae (extend_ae hd v),
    ae_restrict_mem hd] with x hx hx' hD
  rw [hx,hx',indicator_of_mem hD]

theorem extend_inner (hd : MeasurableSet D) (v : Lp ℝ 2 (μ.restrict D)) (w : Lp ℝ 2 μ) :
    ⟪extend hd v,w⟫ = ⟪v,trim D w⟫ := by
  rw [L2.inner_def,L2.inner_def,← integral_indicator hd]
  apply integral_congr_ae
  filter_upwards [extend_ae hd v,(ae_restrict_iff' hd).mp (trim_ae D w)] with x hx hw
  rw [hx]
  by_cases h : x ∈ D
  · rw [indicator_of_mem h,indicator_of_mem h,hw h]
  rw [indicator_of_notMem h,indicator_of_notMem h,inner_zero_left]

#print axioms trim_bound
#print axioms trim_extend
#print axioms extend_inner
end
end KiwiLean.P4a.Moving
