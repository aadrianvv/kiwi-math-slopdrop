import KiwiLean.R033.WindowPrefixPositive
import KiwiLean.R033.PhysicalTerminalLaw

/-! Any fixed continuous barrier on a compact right-hand slice has a
limiting price. Prefix equilibrium excludes contacts even when the
test barrier is different from the conditioning barrier. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

theorem WindowHistories.compact_price {F : FBM.{0} (1/2)}
    {P : ℕ → ProbabilityMeasure ReverseHistory} {l : ℕ → ℝ} {K : ℕ → ℕ} {f : ℝ → ℝ}
    (p : WindowHistories F P 0 l K (fun _ => f)) (cf : Continuous f)
    (fp : ∀ t ∈ Iic 0, 0 ≤ f t) {g : ℝ → ℝ} (cg : Continuous g) {d : ℝ}
    (small : d ≤ reverseClock 0 1) :
    ∃ c : ℝ, Tendsto (fun n => ((P n).map (reverseAt 0) : Measure C(ℝ,ℝ)).real
      (terminalTest d 0 g)) atTop (𝓝 c) := by
  have agree (r : ℝ) : ∀ᶠ _ : ℕ in atTop, EqOn f f (Ici r) :=
    Eventually.of_forall fun _ _ _ => rfl
  obtain ⟨μ,weak,inv,_⟩ := p.convergence cf fp agree
  let Q := (μ : Measure ReverseHistory).map (reverseSplit 1)
  let γ := reverseProposals F 0 1
  let B := reverseAccept 1 (Icc d 0) g
  have mb : MeasurableSet B := (reverseAccept_closed ..).measurableSet
  have null : Q (frontier B) = 0 := by
    apply prefix_section_null Q γ (reverseAccept_closed ..).measurableSet
      isClosed_frontier.measurableSet (inv 1)
      ((p.tilt (le_refl 1)).accept_positive cf fp agree weak one_pos)
    apply ae_of_all
    intro z
    let L := (reverseProposals_standard F 0).law one_pos
    have le : reverseClock 0 1 ≤ 0 := (reverseWindow_lt (le_refl (reverseClock 0 1))).le
    have H := reverse_contact_slice (exp_pos _) (reverseClock_wide le_rfl one_pos)
      (sub_nonneg.mpr small) (sub_nonneg.mpr le) L (MeasurePreserving.id γ)
      (ae_of_all _ fun _ _ => rfl) cg z.2
    simpa only [log_exp,sub_sub_cancel,add_sub_cancel] using H
  have tw := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous P μ weak
    (reverseSplit_continuous 1)
  have lim := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' tw null)
  refine ⟨_,lim.congr ?_⟩
  intro n
  change ((P n).map (reverseSplit 1) : Measure _).real B = _
  rw [measureReal_def,measureReal_def,ProbabilityMeasure.map_apply' _
    (reverseSplit_continuous 1).measurable.aemeasurable mb,ProbabilityMeasure.map_apply' _
    (reverseAt_continuous 0).measurable.aemeasurable (terminalTest_meas ..)]
  congr 2
  ext z
  simp [B,reverseAccept,reverseSplit,initialSplit,reverseRows,suffixAt,reverseAt,terminalTest]

#print axioms WindowHistories.compact_price
end KiwiLean.R033
