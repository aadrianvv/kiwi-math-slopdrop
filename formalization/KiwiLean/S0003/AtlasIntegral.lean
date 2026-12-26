import KiwiLean.S0003.ChartRepresentative

/-! Integrated mesh intensity on chart pieces. The dominant
function is exactly Γ_d times the volume Jacobian. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped Topology
namespace Arrangement

variable {d : ℕ}

lemma jacobian_cont : Continuous (jacobian (d := d)) := by
  change Continuous (fun A : Chart d => jacobian A)
  simp only [jacobian,←LinearMap.det_toMatrix']
  apply Continuous.abs
  apply Continuous.matrix_det
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  simp only [LinearMap.toMatrix'_apply]
  exact (continuous_apply i).comp (continuous_id.clm_apply continuous_const)

structure ChartRegion (U : Set (Coord d)) (A : Coord d → Chart d) : Prop where
  measurable : MeasurableSet U
  compact : IsCompact (closure U)
  regular : ContinuousOn A (closure U)
  invertible : ∀ z ∈ closure U, 0 < jacobian (A z)

variable {U : Set (Coord d)} {A : Coord d → Chart d}

lemma ChartRegion.regularChance (R : ChartRegion U A) (h : 3 ≤ d) {c : ℝ} (p : 0 < c) :
    ContinuousOn (fun z => representativeChance c (A z)) (closure U) := by
  have E := R.compact.image_of_continuousOn R.regular
  have J : ∀ B ∈ A '' closure U, 0 < jacobian B := by
    rintro _ ⟨z,hz,rfl⟩
    exact R.invertible z hz
  exact (representative_continuous h p E J).comp R.regular (mapsTo_image _ _)

lemma piece_bound (h : 3 ≤ d) {c : ℝ} (cp : 0 < c) (A : Chart d) (a : 0 < jacobian A) :
    ‖representativeChance c A / c^d‖ ≤ gumbelIntensity d * jacobian A := by
  obtain ⟨P,Q⟩ := representative_bound h cp A a
  rw [←div_div] at P Q
  rw [Real.norm_eq_abs,abs_of_nonneg (by simpa using (le_div_iff₀ a).mp P)]
  exact (div_le_iff₀ a).mp Q

lemma piece_limit (h : 3 ≤ d) (A : Chart d) (a : 0 < jacobian A) :
    Tendsto (fun c => representativeChance c A / c^d)
      (𝓝[>] 0) (𝓝 (gumbelIntensity d * jacobian A)) := by
  refine ((representative_density h A a).mul_const (jacobian A)).congr'
    (Eventually.of_forall fun c => ?_)
  rw [←div_div,div_mul_cancel₀ _ a.ne']

theorem ChartRegion.integrated (R : ChartRegion U A) (h : 3 ≤ d) :
    Tendsto (fun c => (∫ z in U, representativeChance c (A z)) / c^d)
      (𝓝[>] 0) (𝓝 (gumbelIntensity d * ∫ z in U, jacobian (A z))) := by
  let f (z : Coord d) := gumbelIntensity d * jacobian (A z)
  have J : ContinuousOn f (closure U) :=
    continuousOn_const.mul (jacobian_cont.comp_continuousOn R.regular)
  have M : ∀ᵐ z ∂volume.restrict U, z ∈ U := ae_restrict_mem R.measurable
  simp_rw [←integral_div,←integral_const_mul]
  apply tendsto_integral_filter_of_dominated_convergence f
  · filter_upwards [self_mem_nhdsWithin] with c cp
    exact ((R.regularChance h cp).div_const _).aestronglyMeasurable_of_subset_isCompact
      R.compact R.measurable subset_closure
  · filter_upwards [self_mem_nhdsWithin] with c cp
    exact M.mono fun z hz => piece_bound h cp _ (R.invertible z (subset_closure hz))
  · exact (J.integrableOn_compact R.compact).mono_set subset_closure
  exact M.mono fun z hz => piece_limit h _ (R.invertible z (subset_closure hz))

variable {ι : Type*} [Fintype ι]

def atlasVolume (U : ι → Set (Coord d)) (A : ι → Coord d → Chart d) :=
  ∑ j, ∫ z in U j, jacobian (A j z)

def atlasMass (U : ι → Set (Coord d)) (A : ι → Coord d → Chart d) (c : ℝ) :=
  (∑ j, ∫ z in U j, representativeChance c (A j z)) / c^d

theorem atlas_limit (h : 3 ≤ d) {U : ι → Set (Coord d)} {A : ι → Coord d → Chart d}
    (R : ∀ j, ChartRegion (U j) (A j)) :
    Tendsto (atlasMass U A) (𝓝[>] 0) (𝓝 (atlasVolume U A * gumbelIntensity d)) := by
  unfold atlasMass atlasVolume
  rw [mul_comm,Finset.mul_sum]
  simp_rw [Finset.sum_div]
  exact tendsto_finsetSum _ (fun j _ => (R j).integrated h)

end Arrangement
end KiwiLean.S0003
