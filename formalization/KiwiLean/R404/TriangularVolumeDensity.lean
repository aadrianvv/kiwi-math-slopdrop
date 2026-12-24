import KiwiLean.R404.TriangularPositiveProfile
import KiwiLean.R404.PositiveTentMeasure
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! R404 §5: the smooth common profile is the actual density of
the positive-volume vague limit. The equality of Radon measures
follows from compact tent tests, not from an assumed density. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal Topology BoundedContinuousFunction CompactlySupported ContDiff

namespace KiwiLean.R404.Triangular
local instance : LocallyCompactSpace PositiveScaledVolume := isOpen_Ioi.locallyCompactSpace

def positiveVolumeLebesgue : Measure PositiveScaledVolume :=
  (volume : Measure ℝ).comap Subtype.val

instance : IsFiniteMeasureOnCompacts positiveVolumeLebesgue :=
  .comap' _ continuous_subtype_val (MeasurableEmbedding.subtype_coe measurableSet_Ioi)

def positiveVolumeDensity (f : ℝ → ℝ) : Measure PositiveScaledVolume :=
  positiveVolumeLebesgue.withDensity (fun x => ENNReal.ofReal (f x.val))

private theorem integral_comap_positive_of_zero {μ : Measure ℝ} {f : ℝ → ℝ}
    (h : ∀ x ≤ 0, f x = 0) :
    (∫ x : PositiveScaledVolume, f x.val ∂μ.comap Subtype.val) = ∫ x, f x ∂μ := by
  rw [integral_subtype_comap measurableSet_Ioi]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => h x (le_of_not_gt hx))

theorem nearCritical_positive_density_eq11 {σ : Type*} [Nonempty σ] {lam : ℝ}
    (P : σ → NearCriticalSpatialPath lam)
    {B : ℝ} (htail : SpatialFiniteTailBound P B)
    (hgood : ∀ L : ℝ, ∃ K ≥ L, GoodSpatialCutoff P K)
    (eq10 : ∀ s a b, 0 < a → a < b → HasWindowEq10 (P s) a b) :
    ∃ f : ℝ → ℝ, ContDiffOn ℝ ∞ f (Ioi 0) ∧ (∀ x > 0, 0 ≤ f x) ∧
      (positiveVolumeDensity f).Regular ∧
      (∀ s (g : C_c(PositiveScaledVolume,ℝ)),
        Tendsto (fun R : ℝ => ∫ v, g v ∂finiteClusterPositiveVolumeMeasure ((P s).p R) R)
          atTop (𝓝 (∫ v, g v ∂positiveVolumeDensity f))) ∧
      ∀ s j {a b : ℝ}, 0 < a → a < b →
        TendstoUniformlyOn (fun R x : ℝ =>
          windowMassValue ((P s).p R) R j ⌊R^volumeExponent*x⌋₊)
          (iteratedDeriv j f) atTop (Icc a b) := by
  obtain ⟨f,hf,nonneg,ht,alim⟩ := nearCritical_positive_profile_eq11 P htail hgood eq10
  obtain ⟨ν,hν,hνl⟩ := nearCritical_finiteVolume_vague P htail hgood
  let s : σ := Classical.choice inferInstance
  have cf : Continuous (fun x : PositiveScaledVolume => f x.val) :=
    continuousOn_iff_continuous_domRestrict.mp hf.continuousOn
  let : ν.Regular := hν
  let : IsLocallyFiniteMeasure (positiveVolumeDensity f) :=
    IsLocallyFiniteMeasure.withDensity_ofReal cf
  have hEq : ν = positiveVolumeDensity f := by
    apply positiveMeasures_ext_of_tents
    intro c r hr hp
    let a := (c-r)/2
    let b := c+r+1
    have ha : 0 < a := half_pos hp
    have hab : a < b := by dsimp [a,b]; linarith
    have cover : Metric.closedBall c r ⊆ Ioo a b := by
      intro x hx
      rw [Metric.mem_closedBall,Real.dist_eq,abs_le] at hx
      exact ⟨by dsimp [a]; linarith only [hx.1,hp],by dsimp [b]; linarith only [hx.2]⟩
    let z : WindowTent a b := ⟨(c,r),hr,cover⟩
    let T : C_c(PositiveScaledVolume,ℝ) :=
      ⟨⟨fun x => tent c r x.val,(tent_lipschitz c r).continuous.comp continuous_subtype_val⟩,
        hasCompactSupport_positiveTent hp⟩
    have hlim : Tendsto (fun R : ℝ => finiteClusterAtomTest ((P s).p R) R (windowTentBCF z))
        atTop (𝓝 (∫ x : PositiveScaledVolume, tent c r x.val ∂ν)) := by
      refine (hνl s T).congr' ?_
      filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
      rw [finiteClusterAtomTest_eq_integral ((P s).p R) hR]
      exact integral_comap_positive_of_zero (f := windowTentBCF z)
        (fun x hx => windowTentBCF_zero_le z (hx.trans ha.le))
    have equality : (∫ x : PositiveScaledVolume, tent c r x.val ∂ν) =
        ∫ x in Icc a b, tent c r x * f x :=
      tendsto_nhds_unique hlim (ht s ha hab z)
    rw [equality,positiveVolumeDensity,
      integral_withDensity_eq_integral_toReal_smul (cf.measurable.ennreal_ofReal)
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have Hfix : (∫ x : PositiveScaledVolume, (ENNReal.ofReal (f x.val)).toReal •
        tent c r x.val ∂positiveVolumeLebesgue) =
        ∫ x : PositiveScaledVolume, tent c r x.val * f x.val ∂positiveVolumeLebesgue := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        change (ENNReal.ofReal (f x.val)).toReal • tent c r x.val = tent c r x.val * f x.val
        rw [ENNReal.toReal_ofReal (nonneg x.val x.property),smul_eq_mul,mul_comm]
    rw [Hfix,positiveVolumeLebesgue,integral_subtype_comap measurableSet_Ioi (fun x : ℝ => tent c r x * f x)]
    have van (x : ℝ) (hx : x ∉ Icc a b) : tent c r x * f x = 0 := by
      have far : ¬ dist x c ≤ r := fun h =>
        hx (Ioo_subset_Icc_self (cover (Metric.mem_closedBall.mpr h)))
      simp [tent,max_eq_left (sub_nonpos.mpr (le_of_not_ge far))]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero van]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0:ℝ)) (fun x hx =>
      van x (fun H => hx (ha.trans_le H.1)))).symm
  exact ⟨f,hf,nonneg,hEq ▸ hν,hEq ▸ hνl,alim⟩

#print axioms nearCritical_positive_density_eq11

end KiwiLean.R404.Triangular

