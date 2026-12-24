import KiwiLean.R403KernelHull

/-!
# R403: the physical symbol of an exponential Riesz basis

A compactly supported unit bump and its disjoint translates produce a
uniformly continuous, bounded, finite-propagation integral kernel with
the orthogonal projection laws. Its physical quadratic gap from the
band indicator is uniform on the whole of L¹ ∩ L².
-/

open Filter MeasureTheory Set TopologicalSpace Topology FourierTransform
open scoped ENNReal lp ComplexInnerProductSpace Real ComplexConjugate Classical
noncomputable section
namespace KiwiLean.R403.Transfer

local notation "adj" => ContinuousLinearMap.adjoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {s K : Set E} {u : E → ℂ}
    {I : Lp ℂ 2 (volume.restrict s) →ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure E)}
    {g : Lp ℂ 2 (volume : Measure E)}

/-- The diagonal physical comparison tested only on L¹∩L². -/
def BandGap (s : Set E) (q : E × E → ℂ) (γ : ℝ) : Prop :=
  ∀ u : E → ℂ, Integrable u → MemLp u 2 volume →
    |(∫ ξ in s, ‖𝓕 u ξ‖ ^ 2) - quadratic q u| ≤ γ * ∫ v, ‖u v‖ ^ 2

/-- The properties of the actual kernel needed on its entire orbit.
The support bound is in the physical, not angular, coordinates. -/
structure Symbol (s : Set E) (q : C(E × E, ℂ)) (γ C R : ℝ) : Prop where
  bound : ∀ z, ‖q z‖ ≤ C
  propagation : ∀ v w, R ≤ dist v w → q (v,w) = 0
  symmetry : ∀ v w, q (v,w) = conj (q (w,v))
  convolution : ∀ v w, (∫ u, q (v,u) * q (u,w)) = q (v,w)
  gap : BandGap s q γ

lemma band_diagonal (hs : MeasurableSet s)
    (hi : ∀ f, ⇑(𝓕 (I f) : Lp ℂ 2 (volume : Measure E)) =ᵐ[volume] s.indicator ⇑f)
    (hu : Integrable u) (hg : ⇑g =ᵐ[volume] u) :
    ‖Angle.imageProjection I g‖ ^ 2 = ∫ ξ in s, ‖𝓕 u ξ‖ ^ 2 := by
  let J := (Lp.fourierTransformₗᵢ E ℂ).toLinearIsometry.comp I
  have he : adj I.toContinuousLinearMap g = adj J.toContinuousLinearMap (𝓕 g) := by
    apply ext_inner_left ℂ
    intro f
    rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]
    exact (Lp.inner_fourier_eq (I f) g).symm
  have he' : ⇑(adj I.toContinuousLinearMap g) =ᵐ[volume.restrict s] 𝓕 u := by
    rw [he]
    exact (Band.extension_adjoint (J := J) hs hi _).trans (Trace.plancherel_repr g hu hg).restrict
  change ‖I (adj I.toContinuousLinearMap g)‖ ^ 2 = _
  rw [I.norm_map, ← vector_integral]
  exact integral_congr_ae (he'.mono fun _ hv ↦ by simp only [hv])

private lemma impulse_norm {ι : Type*} (i : ι) : ‖impulse i‖ = 1 := by
  rw [impulse, lp.norm_single (by norm_num), norm_one]

open Band Angle

theorem physical_symbol (hK : IsCompact K)
    (h : HasExponentialBasis (volume.restrict (interior K))) :
    ∃ (q : C(E × E, ℂ)) (γ C R : ℝ), 0 ≤ γ ∧ γ < 1 ∧ 0 < C ∧ 0 < R ∧
      UniformContinuous q ∧ Symbol (interior K) q γ C R := by
  obtain ⟨Λ, _, I, J, b, r, hΛ, _, hr, ht, hc, hcomp, _, hz, _, hi, hj, hgap⟩ :=
    h.physical_angle hK
  have : Countable Λ := hΛ
  let a := fun i : Λ ↦ moved b (i : E)
  have ha : Rows a := fun _ _ hne ↦ moved_disjoint ht hz hne
  obtain ⟨C, hC⟩ := (hcomp.isCompact_range hc).exists_bound_of_continuousOn continuousOn_id
  have hb (i : Λ) (v : E) : ‖a i v‖ ≤ C + 1 := by
    exact (hC _ ⟨_, rfl⟩).trans (by linarith)
  have hC' : 0 < C + 1 := by
    have h₀ : ‖b 0‖ ≤ C := hC _ ⟨_, rfl⟩
    linarith [norm_nonneg (b 0)]
  have hu : UniformContinuous (physical a) := by
    apply ha.uniform hC' hb
    intro ε hε
    obtain ⟨δ, hδ, he⟩ := Metric.uniformContinuous_iff.mp
      (hcomp.uniformContinuous_of_continuous hc) ε hε
    refine ⟨δ, hδ, fun i v w hv ↦ ?_⟩
    apply he
    rwa [dist_add_right]
  let R := (2 * π)⁻¹ * r
  let q : C(E × E, ℂ) := ⟨physical a, hu.continuous⟩
  refine ⟨q, _, (C + 1)^2, R, norm_nonneg _, hgap, by positivity, by unfold R; positivity,
    hu, fun z ↦ ha.bound hb z.1 z.2, ha.propagation ?_, Rows.symmetry, ha.convolution ?_, ?_⟩
  · intro i v w hd
    have hu' := norm_sub_le (v + (2 * π)⁻¹ • (i : E)) (w + (2 * π)⁻¹ • (i : E))
    rw [add_sub_add_right_eq_sub] at hu'
    rw [dist_eq_norm] at hd
    unfold R at hd
    by_cases h' : (2 * π)⁻¹ * r / 2 ≤ ‖v + (2 * π)⁻¹ • (i : E)‖
    · exact Or.inl (hz _ h')
    · exact Or.inr (hz _ (by linarith))
  · intro i
    have he : ∫ v, ‖a i v‖ ^ 2 = ∫ v, ‖J (impulse i) v‖ ^ 2 :=
      integral_congr_ae ((hj i).mono fun _ hv ↦ by simp only [hv, a])
    rw [he, vector_integral, J.norm_map, impulse_norm, one_pow]
  · intro u hu' hl
    have he : (∫ v, ‖u v‖ ^ 2) = ‖hl.toLp u‖ ^ 2 := by
      rw [← vector_integral]
      exact integral_congr_ae (hl.coeFn_toLp.mono fun _ hv ↦ by simp only [hv])
    have hc' (i : Λ) : Continuous (a i) := hc.comp (continuous_id.add continuous_const)
    change |(∫ ξ in interior K, ‖𝓕 u ξ‖ ^ 2) - quadratic (physical a) u| ≤ _
    rw [he, ← ha.energy hb hc' hj hu' hl.coeFn_toLp,
      ← band_diagonal isOpen_interior.measurableSet hi hu' hl.coeFn_toLp]
    exact energy_gap (imageProjection_star _) (imageProjection_star _) le_rfl _

#print axioms physical_symbol

end KiwiLean.R403.Transfer
