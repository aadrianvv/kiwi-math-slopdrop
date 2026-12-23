import KiwiLean.S0012.ConsistentSplitTransfer
import KiwiLean.S0012.ConeBorel
import KiwiLean.S0012.SpineStepLaw
import Mathlib.Analysis.SpecificLimits.Basic

namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology MeasureTheory Classical BigOperators
noncomputable section
variable (ν : Measure ℕ) [IsProbabilityMeasure ν]

theorem illegal_cone_zero (μ : Measure BoundaryRay) (T : Tree)
    (hS : μ (treeBoundary T)ᶜ=0) (v : Address) (hV : ¬Legal T v) :
    μ (addressCone v)=0 := by
  apply le_antisymm _ bot_le
  apply (measure_mono ?_).trans_eq hS
  intro x hx hT
  exact hV (by
    change LegalRay T x.seq at hT
    have H := hT v.length
    change rayPrefix x.seq v.length=v at hx
    rwa [hx] at H)

theorem ae_local_agreement_implies_global (M U : Tree→Measure BoundaryRay)
    [∀ T,IsProbabilityMeasure (M T)] [∀ T,IsProbabilityMeasure (U T)]
    (hMS : ∀ᵐ T ∂gw ν,M T (treeBoundary T)ᶜ=0)
    (hUS : ∀ᵐ T ∂gw ν,U T (treeBoundary T)ᶜ=0)
    (hMC : ∀ᵐ T ∂gw ν,∀ v,Legal T v→∀ B : Set BoundaryRay,MeasurableSet B →
      M T (B∩addressCone v)=M T (addressCone v)*M (below T v) (prependRay v ⁻¹' B))
    (hUC : ∀ᵐ T ∂gw ν,∀ v,Legal T v→∀ B : Set BoundaryRay,MeasurableSet B →
      U T (B∩addressCone v)=U T (addressCone v)*U (below T v) (prependRay v ⁻¹' B))
    (hLocal : ∀ᵐ T ∂gw ν,∀ i, i<T []→(M T).real (addressCone [i])=(U T).real (addressCone [i])) :
    ∀ᵐ T ∂gw ν,M T=U T := by
  have H : ∀ᵐ T ∂gw ν,∀ v,∀ i, i<T v→actualSplit M T v i=actualSplit U T v i := by
    apply ae_all_iff.mpr
    intro v
    filter_upwards [(below_preserving ν v).quasiMeasurePreserving.tendsto_ae hLocal] with T ht
    intro i hi
    exact ht i (by simpa [below] using hi)
  filter_upwards [H,hMS,hUS,hMC,hUC] with T ht hm hu hmC huC
  apply measure_ext_cones (M T) (U T)
  intro v
  by_cases hv : Legal T v
  · have eq := pathMass_congr_legal T _ _ ht v hv
    rw [actual_split_pathMass M T hmC v hv,actual_split_pathMass U T huC v hv] at eq
    unfold Measure.real at eq
    have E := congrArg ENNReal.ofReal eq
    rwa [ENNReal.ofReal_toReal (measure_ne_top _ _),ENNReal.ofReal_toReal (measure_ne_top _ _)] at E
  · rw [illegal_cone_zero (M T) T hm v hv,illegal_cone_zero (U T) T hu v hv]

def localChildDefect (M U : Tree→Measure BoundaryRay) (i : ℕ) (T : Tree) : ℝ :=
  |(M T).real (addressCone [i])-(U T).real (addressCone [i])|

def localDefectEvent (M U : Tree→Measure BoundaryRay) (i : ℕ) (δ : ℝ) : Set Tree :=
  {T | i<T [] ∧ δ≤localChildDefect M U i T}

theorem measurable_localDefectEvent (M U : Tree→Measure BoundaryRay)
    (hm : ∀ v, Measurable (fun T => M T (addressCone v))) (hu : ∀ v,Measurable (fun T=>U T (addressCone v)))
    (i : ℕ) (δ : ℝ) : MeasurableSet (localDefectEvent M U i δ) := by
  apply (measurableSet_lt measurable_const (measurable_pi_apply [])).inter
  have H : Measurable (fun T => (M T).real (addressCone [i])-(U T).real (addressCone [i])) := (hm [i]).ennreal_toReal.sub (hu [i]).ennreal_toReal
  exact measurableSet_le measurable_const (continuous_abs.measurable.comp H)

theorem positive_local_event_of_not_ae (M U : Tree→Measure BoundaryRay) (w : Tree→ℝ≥0∞)
    (hw : Measurable w) (hwp : ∀ᵐ T ∂gw ν,w T≠0)
    (hne : ¬∀ᵐ T ∂gw ν,∀ i,i<T []→(M T).real (addressCone [i])=(U T).real (addressCone [i])) :
    ∃ i : ℕ, ∃ δ>0,0<spineLaw ν w (localDefectEvent M U i δ) := by
  by_contra! h
  apply hne
  have ha (i : ℕ) (n : ℕ) : ∀ᵐ T ∂gw ν,T∉localDefectEvent M U i (1/((n:ℝ)+1)) := by
    rw [←spineLaw_ae_iff ν w hw hwp]
    rw [ae_iff]
    simpa using le_antisymm (h i _ (by positivity)) bot_le
  filter_upwards [ae_all_iff.mpr (fun i=>ae_all_iff.mpr (ha i))] with T ht
  intro i hi
  have H : ∀ n : ℕ,localChildDefect M U i T≤1/((n:ℝ)+1) := by
    intro n
    exact (lt_of_not_ge (fun hδ=>ht i n ⟨hi,hδ⟩)).le
  have z : localChildDefect M U i T≤0 :=
    ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat H
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm z (abs_nonneg _)))

#print axioms ae_local_agreement_implies_global
#print axioms positive_local_event_of_not_ae
end
end KiwiLean.S0012
