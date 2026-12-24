import KiwiLean.R404.TriangularCylinderHarris
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! R404: realize all triangular site parameters as threshold maps
of a single independent uniform site array. Provides true monotonicity
at all parameters, without assuming near-critical RSW far beyond
the characteristic length. -/

noncomputable section

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KiwiLean.R404.Triangular

def shortcutUniformLaw : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)

instance : IsProbabilityMeasure shortcutUniformLaw := by
  constructor
  rw [shortcutUniformLaw,Measure.restrict_apply_univ,Real.volume_Icc]
  norm_num

def shortcutThresholdBit (p : Set.Icc (0 : ℝ) 1) (u : ℝ) : Bool :=
  if u ≤ p.val then true else false

theorem measurable_shortcutThresholdBit (p : Set.Icc (0 : ℝ) 1) :
    Measurable (shortcutThresholdBit p) := by
  classical
  exact measurable_const.piecewise measurableSet_Iic measurable_const

theorem shortcutUniformLaw_map_thresholdBit (p : Set.Icc (0 : ℝ) 1) :
    shortcutUniformLaw.map (shortcutThresholdBit p) = bernoulliMeasure true false p := by
  have Hₜ : shortcutThresholdBit p ⁻¹' ({true} : Set Bool) = Iic p.val := by
    ext u
    by_cases h : u ≤ p.val <;> simp [shortcutThresholdBit,h]
  have H𝒻 : shortcutThresholdBit p ⁻¹' ({false} : Set Bool) = Ioi p.val := by
    ext u
    by_cases h : u ≤ p.val <;> simp [shortcutThresholdBit,h,lt_of_not_ge]
  have hT : Iic p.val ∩ Icc (0 : ℝ) 1 = Icc 0 p.val := by
    ext u
    exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans p.property.2⟩⟩
  have hF : Ioi p.val ∩ Icc (0 : ℝ) 1 = Ioc p.val 1 := by
    ext u
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,p.property.1.trans h.1.le,h.2⟩⟩
  rw [ext_iff_measureReal_singleton]
  intro v
  cases v
  · rw [map_measureReal_apply (measurable_shortcutThresholdBit p) (measurableSet_singleton false),H𝒻]
    rw [bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton false) (by simp) (by simp)]
    rw [measureReal_def,shortcutUniformLaw,Measure.restrict_apply measurableSet_Ioi,hF,Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr p.property.2)]
  · rw [map_measureReal_apply (measurable_shortcutThresholdBit p) (measurableSet_singleton true),Hₜ]
    rw [bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton true) (by simp) (by simp)]
    rw [measureReal_def,shortcutUniformLaw,Measure.restrict_apply measurableSet_Iic,hT,Real.volume_Icc,
      sub_zero,ENNReal.toReal_ofReal p.property.1]

def shortcutUniformProduct : Measure (Site → ℝ) :=
  Measure.infinitePi (fun _ : Site => shortcutUniformLaw)

instance : IsProbabilityMeasure shortcutUniformProduct := by unfold shortcutUniformProduct; infer_instance

def shortcutThresholdConfig (p : Set.Icc (0 : ℝ) 1) (u : Site → ℝ) : Config :=
  fun i => shortcutThresholdBit p (u i)

theorem measurePreserving_shortcutThresholdConfig (p : Set.Icc (0 : ℝ) 1) :
    MeasurePreserving (shortcutThresholdConfig p) shortcutUniformProduct (siteLaw p) := by
  refine ⟨Measurable.of_eval (fun i => (measurable_shortcutThresholdBit p).comp (measurable_pi_apply i)),?_⟩
  change (Measure.infinitePi (fun _ : Site => shortcutUniformLaw)).map
    (fun (u : Site → ℝ) (i : Site) => shortcutThresholdBit p (u i)) = siteLaw p
  rw [Measure.infinitePi_map_pi _ (fun _ => measurable_shortcutThresholdBit p)]
  simp only [shortcutUniformLaw_map_thresholdBit,siteLaw]

theorem shortcutThresholdConfig_increasing {p q : Set.Icc (0 : ℝ) 1} (h : p ≤ q) (u : Site → ℝ) :
    colorBelow (shortcutThresholdConfig q u) (shortcutThresholdConfig p u) := by
  intro i hi
  change shortcutThresholdBit p (u i) = true at hi
  have hP : u i ≤ p.val := by
    by_contra hn
    simp [shortcutThresholdBit,hn] at hi
  change shortcutThresholdBit q (u i) = true
  exact ite_eq_left (hP.trans h)

theorem siteLaw_real_mono_of_increasing {p q : Set.Icc (0 : ℝ) 1} (h : p ≤ q)
    {A : Set Config} (hA : MeasurableSet A) (hInc : IncreasingColors A) :
    (siteLaw p).real A ≤ (siteLaw q).real A := by
  rw [← (measurePreserving_shortcutThresholdConfig p).measureReal_preimage hA.nullMeasurableSet,
    ← (measurePreserving_shortcutThresholdConfig q).measureReal_preimage hA.nullMeasurableSet]
  exact measureReal_mono (fun u hu => hInc hu (shortcutThresholdConfig_increasing h u))

theorem siteLaw_real_antitone_of_decreasing {p q : Set.Icc (0 : ℝ) 1} (h : p ≤ q)
    {A : Set Config} (hA : MeasurableSet A)
    (hDec : ∀ ⦃old new⦄, old ∈ A → colorBelow old new → new ∈ A) :
    (siteLaw q).real A ≤ (siteLaw p).real A := by
  rw [← (measurePreserving_shortcutThresholdConfig p).measureReal_preimage hA.nullMeasurableSet,
    ← (measurePreserving_shortcutThresholdConfig q).measureReal_preimage hA.nullMeasurableSet]
  exact measureReal_mono (fun u hu => hDec hu (shortcutThresholdConfig_increasing h u))

#print axioms siteLaw_real_mono_of_increasing
#print axioms siteLaw_real_antitone_of_decreasing

end KiwiLean.R404.Triangular
