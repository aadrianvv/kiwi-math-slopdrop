import KiwiLean.R404.TriangularRemoveVolumeCutoff
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-! R404 §4: common compactly-supported test limits are represented
by one positive-axis Radon measure, not just independently chosen
pointwise test values. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal NNReal Classical Real BigOperators Topology CompactlySupported

namespace KiwiLean.R404

theorem measure_of_common_compact_test_limits {X ι σ : Type*}
    [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [Nonempty σ] {l : Filter ι} [l.NeBot] (μ : σ → ι → Measure X)
    [∀ j i, IsFiniteMeasure (μ j i)]
    (hTest : ∀ f : C_c(X,ℝ), ∃ a : ℝ, ∀ j,
      Tendsto (fun i => ∫ x, f x ∂μ j i) l (𝓝 a)) :
    ∃ ν : Measure X, ν.Regular ∧ ∀ j (f : C_c(X,ℝ)),
      Tendsto (fun i => ∫ x, f x ∂μ j i) l (𝓝 (∫ x, f x ∂ν)) := by
  let j₀ : σ := Classical.choice inferInstance
  let c (f : C_c(X,ℝ)) : ℝ := (hTest f).choose
  have hc (f : C_c(X,ℝ)) (j : σ) : Tendsto (fun i => ∫ x, f x ∂μ j i) l (𝓝 (c f)) :=
    (hTest f).choose_spec j
  have hInt (f : C_c(X,ℝ)) (j : σ) (i : ι) : Integrable f (μ j i) :=
    f.toBoundedContinuousFunction.integrable (μ := μ j i)
  let L : C_c(X,ℝ) →ₗ[ℝ] ℝ :=
    { toFun := c
      map_add' := by
        intro f g
        apply tendsto_nhds_unique (hc (f+g) j₀)
        refine ((hc f j₀).add (hc g j₀)).congr ?_
        intro i
        exact (integral_add (hInt f j₀ i) (hInt g j₀ i)).symm
      map_smul' := by
        intro t f
        apply tendsto_nhds_unique (hc (t•f) j₀)
        refine ((hc f j₀).const_mul t).congr ?_
        intro i
        change t*(∫ x, f x ∂μ j₀ i) = ∫ x, t*f x ∂μ j₀ i
        rw [integral_const_mul] }
  have hL : Monotone L := by
    intro f g hfg
    exact le_of_tendsto_of_tendsto (hc f j₀) (hc g j₀) (Eventually.of_forall fun i =>
      integral_mono (hInt f j₀ i) (hInt g j₀ i) hfg)
  let Λ : C_c(X,ℝ) →ₚ[ℝ] ℝ := ⟨L,hL⟩
  refine ⟨RealRMK.rieszMeasure Λ,inferInstance,fun j f => ?_⟩
  rw [RealRMK.integral_rieszMeasure Λ f]
  exact hc f j

namespace Triangular

abbrev PositiveScaledVolume := Set.Ioi (0:ℝ)

def finiteClusterPositiveVolumeMeasure (p : Set.Icc (0:ℝ) 1) (R : ℝ) :
    Measure PositiveScaledVolume :=
  (finiteClusterVolumeMeasure p R).comap Subtype.val

instance finiteClusterVolumeMeasure_isFinite (p : Set.Icc (0:ℝ) 1) (R : ℝ) :
    IsFiniteMeasure (finiteClusterVolumeMeasure p R) := by
  unfold finiteClusterVolumeMeasure
  refine ⟨?_⟩
  rw [Measure.smul_apply,smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (measure_lt_top (Measure.map (scaledClusterVolume R) _) univ)

instance finiteClusterPositiveVolumeMeasure_isFinite (p : Set.Icc (0:ℝ) 1) (R : ℝ) :
    IsFiniteMeasure (finiteClusterPositiveVolumeMeasure p R) := by
  unfold finiteClusterPositiveVolumeMeasure
  infer_instance

private theorem extend_positive_compact_test (f : C_c(PositiveScaledVolume,ℝ)) :
    ∃ g : BoundedContinuousFunction ℝ ℝ, ∃ δ > 0,
      (∀ x ≤ δ, g x = 0) ∧ ∀ x : PositiveScaledVolume, g x.val = f x := by
  let w : PositiveScaledVolume := ⟨1,by norm_num⟩
  let S : Set PositiveScaledVolume := {w} ∪ tsupport f
  have hS : IsCompact S := isCompact_singleton.union f.hasCompactSupport
  have hSN : S.Nonempty := ⟨w,Or.inl rfl⟩
  obtain ⟨z,hz,hMin⟩ := hS.exists_isMinOn hSN
    (continuous_subtype_val.continuousOn : ContinuousOn (fun x : PositiveScaledVolume => x.val) S)
  let δ : ℝ := z.val/2
  have hz₀ : 0 < (z:ℝ) := z.property
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hd : δ < (z:ℝ) := by dsimp [δ]; linarith only [hz₀]
  have hZero (x : PositiveScaledVolume) (hx : x.val ≤ δ) : f x = 0 := by
    by_contra hf
    have H : x ∈ S := Or.inr (subset_tsupport _ (show x ∈ Function.support f from hf))
    exact (not_le_of_gt (hx.trans_lt hd)) (hMin H)
  let F : C(ℝ,PositiveScaledVolume) :=
    ⟨fun x => ⟨max x δ,hδ.trans_le (le_max_right _ _)⟩,
      (continuous_id.max continuous_const).subtype_mk _⟩
  let g := f.toBoundedContinuousFunction.compContinuous F
  refine ⟨g,δ,hδ,?_,?_⟩
  · intro x hx
    change f (F x) = 0
    exact hZero (F x) (by change max x δ ≤ δ; exact max_le hx le_rfl)
  · intro x
    by_cases h : x.val ≤ δ
    · change f (F x.val) = f x
      rw [hZero x h,hZero (F x.val) (by change max x.val δ ≤ δ; exact max_le h le_rfl)]
    · have hEq : F x.val = x := Subtype.ext (max_eq_left (lt_of_not_ge h).le)
      change f (F x.val) = f x
      rw [hEq]

theorem nearCritical_finiteVolume_vague {σ : Type*} [Nonempty σ] {lam : ℝ}
    (P : σ → NearCriticalSpatialPath lam) {B : ℝ} (hTail : SpatialFiniteTailBound P B)
    (hGood : ∀ L : ℝ, ∃ K ≥ L, GoodSpatialCutoff P K) :
    ∃ ν : Measure PositiveScaledVolume, ν.Regular ∧ ∀ j (f : C_c(PositiveScaledVolume,ℝ)),
      Tendsto (fun R : ℝ => ∫ v, f v ∂finiteClusterPositiveVolumeMeasure ((P j).p R) R)
        atTop (𝓝 (∫ v, f v ∂ν)) := by
  let : LocallyCompactSpace PositiveScaledVolume := isOpen_Ioi.locallyCompactSpace
  apply measure_of_common_compact_test_limits (fun j R => finiteClusterPositiveVolumeMeasure ((P j).p R) R)
  intro f
  obtain ⟨g,δ,hδ,hg,hExt⟩ := extend_positive_compact_test f
  obtain ⟨a,ha⟩ := finiteClusterVolume_test_common_limit P hTail hGood g hδ hg
  refine ⟨a,fun j => (ha j).congr ?_⟩
  intro R
  let μ := finiteClusterVolumeMeasure ((P j).p R) R
  change (∫ x, g x ∂μ) = ∫ x : PositiveScaledVolume, f x ∂μ.comap Subtype.val
  rw [show (∫ x : PositiveScaledVolume, f x ∂μ.comap Subtype.val) =
      ∫ x : PositiveScaledVolume, g x.val ∂μ.comap Subtype.val by
        apply integral_congr_ae
        exact Eventually.of_forall fun x => (hExt x).symm,
    integral_subtype_comap measurableSet_Ioi,← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  by_cases hx : x ∈ Ioi (0:ℝ)
  · exact (indicator_of_mem hx _).symm
  · rw [indicator_of_notMem hx]
    exact hg x ((le_of_not_gt hx).trans hδ.le)

#print axioms measure_of_common_compact_test_limits
#print axioms nearCritical_finiteVolume_vague

end Triangular
end KiwiLean.R404

