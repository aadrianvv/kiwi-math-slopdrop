import KiwiLean.R007.KilledReferenceFlow
/-! Genuine probabilities for continuous monitoring and positive-measure
endpoint rectangles, with a strictly positive leading constant, from the
actual causal Gaussian state rather than a postulated gap. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open scoped ENNReal RealInnerProductSpace Topology

private def indic {S : Type} [MeasurableSpace S] (ν : Measure S) [IsFiniteMeasure ν]
    {A : Set S} (ha : MeasurableSet A) : Lp ℝ 2 ν :=
  indicatorConstLp 2 ha (measure_ne_top ν _) 1

private theorem indic_pos {S : Type} [MeasurableSpace S] {ν : Measure S} [IsFiniteMeasure ν]
    {A : Set S} (ha : MeasurableSet A) (ha' : 0 < ν A) {f : Lp ℝ 2 ν}
    (hf : ∀ᵐ w ∂ν, 0 < f w) : 0 < ⟪f, indic ν ha⟫ := by
  apply Perron.pair_pos hf
  · apply (Lp.coeFn_nonneg _).mp
    have H : ⇑(indic ν ha) =ᵐ[ν] A.indicator (fun _ => (1:ℝ)) := indicatorConstLp_coeFn
    exact H.mono fun w h => h ▸ indicator_nonneg (fun _ _ => zero_le_one) w
  · have hh : ⟪indic ν ha,indic ν ha⟫ = ν.real A :=
      (L2.real_inner_indicatorConstLp_one_indicatorConstLp_one ha ha).trans (by rw [inter_self])
    intro h
    rw [h,inner_zero_left] at hh
    exact (ENNReal.toReal_pos ha'.ne' (measure_ne_top ν _)).ne hh

private theorem rectangle_pair {S Ω : Type} [MeasurableSpace S] [MeasurableSpace Ω]
    {Q : Measure Ω} [IsFiniteMeasure Q] {ν : Measure S} [IsFiniteMeasure ν]
    {K : S × S → ℝ} {T : Perron.Op ν} {X Y : Ω → S} (hk : KernelAction ν K T)
    (hx : Measurable X) (hy : Measurable Y)
    (law : Q.map (fun ω => (X ω,Y ω)) = (ν.prod ν).withDensity (fun p => ENNReal.ofReal (K p)))
    {A B : Set S} (ma : MeasurableSet A) (mb : MeasurableSet B) :
    ⟪indic ν ma,T (indic ν mb)⟫ = Q.real ((X ⁻¹' A) ∩ (Y ⁻¹' B)) := by
  let V := (X ⁻¹' A) ∩ (Y ⁻¹' B)
  have mv : MeasurableSet V := (hx ma).inter (hy mb)
  have H : Q.map (fun w => (X w,Y w)) ≪ ν.prod ν := law.symm ▸ withDensity_absolutelyContinuous _ _
  have ea : ⇑(indic ν ma) =ᵐ[ν] A.indicator (fun _ => (1:ℝ)) := indicatorConstLp_coeFn
  have eb : ⇑(indic ν mb) =ᵐ[ν] B.indicator (fun _ => (1:ℝ)) := indicatorConstLp_coeFn
  have e : (fun w => indic ν ma (X w) * indic ν mb (Y w)) =ᵐ[Q] V.indicator (fun _ => (1:ℝ)) := by
    have l := ae_of_ae_map (hx.prodMk hy).aemeasurable (p := fun p => indic ν ma p.1 = A.indicator (fun _ => (1:ℝ)) p.1)
      (H.ae_le (Measure.quasiMeasurePreserving_fst.ae ea))
    have r := ae_of_ae_map (hx.prodMk hy).aemeasurable (p := fun p => indic ν mb p.2 = B.indicator (fun _ => (1:ℝ)) p.2)
      (H.ae_le (Measure.quasiMeasurePreserving_snd.ae eb))
    filter_upwards [l,r] with w hw hw'
    change indic ν ma (X w) * indic ν mb (Y w) = _
    rw [hw,hw']
    by_cases h : X w ∈ A <;> by_cases h' : Y w ∈ B <;> simp [V,Set.indicator,h,h']
  rw [hk.pair hx hy law (((integrable_const (1:ℝ)).indicator mv).congr e.symm),
    integral_congr_ae e,integral_indicator_const 1 mv]
  simp [V]

theorem stationary_rectangle_prefactor {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {J : KiwiLean.P4a.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P) :
    let Z := state J hidden
    let ν := (noise (Fin 2)).restrict (negative readout)
    ∃ θ : ℝ, 0 ≤ θ ∧ ∀ {A B : Set State}, MeasurableSet A → MeasurableSet B → 0 < ν A → 0 < ν B →
      ∃ c : ℝ, 0 < c ∧ Tendsto (fun t => exp (θ*t) *
        (P.restrict (window Z readout (grid t) 0)).real (((Z 0) ⁻¹' A) ∩ ((Z t) ⁻¹' B))) atTop (𝓝 c) := by
  let ν := (noise (Fin 2)).restrict (negative readout)
  obtain ⟨T,K,θ,δ,C,f,g,h,hk,hl⟩ := causal_killed_asymptotic law
  refine ⟨θ,h.rate,?_⟩
  intro A B ma mb ha hb
  let a := indic ν ma
  let b := indic ν mb
  have hfa : 0 < ⟪a,f⟫ := by
    rw [real_inner_comm]; exact indic_pos ma ha h.f_pos
  have hgb : 0 < ⟪g,b⟫ := indic_pos mb hb h.g_pos
  refine ⟨⟪g,b⟫ * ⟪a,f⟫, mul_pos hgb hfa,?_⟩
  have lim : Tendsto (fun t => ⟪a, Perron.rescaled T θ t b⟫) atTop (𝓝 (⟪g,b⟫ * ⟪a,f⟫)) := by
    have H := ((innerSL ℝ a).continuous.tendsto _).comp (h.limit b)
    simpa [Perron.rank,Function.comp_def,real_inner_smul_right] using H
  refine lim.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  change ⟪a,exp (θ*t) • T t b⟫ = _
  rw [real_inner_smul_right]
  exact congrArg (fun z : ℝ => exp (θ*t)*z)
    (rectangle_pair (hk t ht) (state_meas J hidden _) (state_meas J hidden _) (hl t ht) ma mb)
#print axioms stationary_rectangle_prefactor
end KiwiLean.R007.Gaussian
