import KiwiLean.R033.SignedMarginTransfer

/-! The zero-wall terminal law charges signed paths with a strictly
negative margin, simultaneously for every nonnegative frequency. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

theorem WindowTilt.signed_margin {F : FBM.{0} (1/2)}
    {P : ℕ → ProbabilityMeasure ReverseHistory} {l : ℕ → ℝ} {M : ℝ}
    {K : ℕ → ℕ} {g : ℕ → ℝ → ℝ} (p : WindowTilt F P 0 l K g M)
    (agree : ∀ r : ℝ, ∀ᶠ n in atTop, EqOn (g n) (fun _ => 0) (Ici r))
    {μ : ProbabilityMeasure ReverseHistory} (weak : Tendsto P atTop (𝓝 μ))
    (inv : ReverseInvariant μ (reverseProposals F 0) 0 (fun _ => 0)) :
    0 < (μ.map (reverseSignedAt 0) : Measure C(ℝ,ℝ)).real signedMargin := by
  let Q := (μ : Measure ReverseHistory).map (reverseSplit 1)
  let γ := reverseProposals F 0 1
  let read := fun z : ReverseHead 1 × ReverseHistory => laplaceDecode (z.1 0 + z.2 0)
  have mr : Measurable read := laplaceDecode_meas.comp (by fun_prop)
  have ms : Measurable (fun z : ReverseHead 1 × ReverseHistory => z.2 0) := by fun_prop
  have mc := (reverseSplit_continuous 1).measurable
  have domain : ∀ᵐ z ∂Q, z.2 0 ∈ laplaceDomain := by
    apply (ae_map_iff mc.aemeasurable (ms laplaceDomain_meas)).mpr
    exact p.laplace_support weak 1
  have eq : read ∘ reverseSplit 1 = reverseSignedAt 0 := by
    funext z
    change laplaceDecode (z 0 - z 1 + z 1) = laplaceDecode (z 0)
    rw [sub_add_cancel]
  by_contra! h
  have null := (measureReal_eq_zero_iff).mp (le_antisymm h measureReal_nonneg)
  have no : Q (read ⁻¹' signedMargin) = 0 := by
    rw [ProbabilityMeasure.map_apply' _ (reverseSignedAt_meas 0).aemeasurable
      signedMargin_closed.measurableSet,←eq] at null
    rw [Measure.map_apply mc (mr signedMargin_closed.measurableSet)]
    exact null
  have bad := prefix_accepted_null Q γ (reverseAccept_closed ..).measurableSet (inv 1) no
  obtain ⟨C,cn,price⟩ := reverseWindow_posterior F
  have bound : WindowHeightBound F C := fun wide cover _ cg gp j _ => price wide cover cg gp j
  obtain ⟨J,D,_,_,lim⟩ := WindowTilt.good p.pos cn bound (by norm_num : (0:ℝ)<1/2)
  let G := localGoodPaths (reverseClock 0 1) 0 J D (fun _ => 0)
  have mg : MeasurableSet G := localGoodPaths_meas ..
  have fail : Q ((fun z : ReverseHead 1 × ReverseHistory => z.2 0) ⁻¹' G) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [domain,bad] with z hz hn
    intro hy
    exact signed_margin_section F hz hy hn
  rw [Measure.map_apply mc (ms mg)] at fail
  have miss : (μ.map (reverseAt 1) : Measure C(ℝ,ℝ)).real G = 0 := by
    apply (measureReal_eq_zero_iff).mpr
    rw [ProbabilityMeasure.map_apply' _ (reverseAt_continuous 1).measurable.aemeasurable mg]
    exact fail
  have cost := lim p agree weak 1
  rw [measureReal_compl mg,probReal_univ,miss] at cost
  norm_num at cost

#print axioms WindowTilt.signed_margin
end KiwiLean.R033
