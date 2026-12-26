import KiwiLean.R033.SignedFreshMargin

/-! Stationarity forces every equilibrium null event to be null also
for accepted proposals. A signed margin implies automatic acceptance
against a nonnegative wall. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

theorem prefix_accepted_null {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure (X × Y)) (γ : Measure X) [IsFiniteMeasure P] [IsProbabilityMeasure γ]
    {A S : Set (X × Y)} (ma : MeasurableSet A)
    (inv : (prefixUpdateKernel γ A) ∘ₘ P = P) (null : P S = 0) :
    ∀ᵐ z ∂P, ∀ᵐ u ∂γ, (u,z.2) ∈ A → (u,z.2) ∉ S := by
  have mp : MeasurePreserving (prefixUpdate A) (P.prod γ) P :=
    ⟨prefixUpdate_meas ma,(prefixKernel_realization P γ ma).symm.trans inv⟩
  have no := mp.quasiMeasurePreserving.ae (measure_eq_zero_iff_ae_notMem.mp null)
  filter_upwards [Measure.ae_ae_of_ae_prod no] with z hz
  filter_upwards [hz] with u hu
  intro h
  change prefixUpdate A (z,u) ∉ S at hu
  simpa only [prefixUpdate,prefixCandidate,h,ite_true] using hu

theorem signed_margin_accept {y u : C(ℝ,ℝ)} (hy : y ∈ laplaceDomain)
    (hu : u ∈ laplaceDomain) (h : laplaceDecode u + laplaceDecode y ∈ signedMargin) (t : ℝ) :
    u t + y t ≤ 0 := by
  have eq : u t + y t = sqrt 2 * exp (-t/2) * (laplaceDecode u + laplaceDecode y) (exp (-t)) := by
    calc _ = laplaceObserve (laplaceDecode u) t + laplaceObserve (laplaceDecode y) t := by
                rw [show laplaceObserve (laplaceDecode u) = u from hu,
                  show laplaceObserve (laplaceDecode y) = y from hy]
         _ = _ := by simp [laplaceObserve,mul_add]
  rw [eq]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (nonpos_of_mul_nonpos_right ((h _ (exp_pos _).le).1.trans (by norm_num)) (by positivity))

theorem signed_margin_section (F : FBM.{0} (1/2)) {J D : ℝ} {y : ReverseHistory}
    (hy : y 0 ∈ laplaceDomain)
    (good : y 0 ∈ localGoodPaths (reverseClock 0 1) 0 J D (fun _ => 0))
    (no : ∀ᵐ u ∂reverseProposals F 0 1, (u,y) ∈ reverseAccept 1 (Iic 0) (fun _ => 0) →
      laplaceDecode (u 0 + y 0) ∉ signedMargin) : False := by
  let bad := {v : C(ℝ,ℝ) | (∀ t ∈ Iic (0:ℝ), v t + y 0 t ≤ 0) ∧
    laplaceDecode (v+y 0) ∈ signedMargin}
  have mb : MeasurableSet bad := by
    have H : IsClosed {v : C(ℝ,ℝ) | ∀ t ∈ Iic (0:ℝ), v t + y 0 t ≤ 0} := by
      simp only [ofPred_forall]
      exact isClosed_iInter fun t => isClosed_iInter fun _ =>
        isClosed_le (by fun_prop) continuous_const
    exact H.measurableSet.inter ((laplaceDecode_meas.comp
      (show Measurable (fun v : C(ℝ,ℝ) => v+y 0) by fun_prop)) signedMargin_closed.measurableSet)
  have miss : reverseProposals F 0 1 ((fun u : ReverseHead 1 => u 0) ⁻¹' bad) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [no] with u hu
    rintro ⟨ha,hb⟩
    exact hu (fun t ht => by simpa only [Fin.sum_univ_one] using! ha t ht) hb
  rw [(firstUnit_preserving F).measure_preimage mb.nullMeasurableSet,PathLaw.rowMeasure,
    Measure.map_apply (firstUnitWindow F).path_meas mb] at miss
  apply (fresh_signed_margin F hy good).ne'
  apply (measureReal_eq_zero_iff).mpr
  refine measure_mono_null ?_ miss
  intro z hz
  have dom := (firstUnit_read F z).1
  refine ⟨fun t _ => signed_margin_accept hy dom hz t,?_⟩
  rw [laplaceDecode_add dom hy]
  exact hz

#print axioms signed_margin_section
end KiwiLean.R033
