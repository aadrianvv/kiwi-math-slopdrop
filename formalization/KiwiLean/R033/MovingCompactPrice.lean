import KiwiLean.R033.ExteriorCompactPrice
import Mathlib.MeasureTheory.Measure.DiracProba

/-! Compact barrier convergence is stable under continuous
perturbations converging uniformly on compact time intervals. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

theorem WindowHistories.moving_compact_price {F : FBM.{0} (1/2)}
    {P : ℕ → ProbabilityMeasure ReverseHistory} {l : ℕ → ℝ} {K : ℕ → ℕ} {f : ℝ → ℝ}
    (p : WindowHistories F P 0 l K (fun _ => f)) (cf : Continuous f)
    (fp : ∀ t ∈ Iic 0, 0 ≤ f t) {g : C(ℝ,ℝ)} {u : ℕ → C(ℝ,ℝ)}
    (lim : Tendsto u atTop (𝓝 g)) {d : ℝ}
    (small : d ≤ reverseClock 0 1) :
    ∃ c : ℝ, Tendsto (fun n => ((P n).map (reverseAt 0) : Measure C(ℝ,ℝ)).real
      (terminalTest d 0 (u n))) atTop (𝓝 c) := by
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
      (ae_of_all _ fun _ _ => rfl) g.continuous z.2
    simpa only [log_exp,sub_sub_cancel,add_sub_cancel] using H
  let R (n) := (diracProba (u n)).prod (P n)
  let U := (diracProba g).prod μ
  have tw : Tendsto R atTop (𝓝 U) :=
    (ProbabilityMeasure.continuous_prod.tendsto _).comp
      (((continuous_diracProba.tendsto _).comp lim).prodMk_nhds weak)
  let T (v : C(ℝ,ℝ) × ReverseHistory) :=
    reverseSplit 1 (fun i => v.2 i + (g-v.1))
  have ct : Continuous T := (reverseSplit_continuous 1).comp
    (show Continuous (fun v : C(ℝ,ℝ) × ReverseHistory => fun i => v.2 i + (g-v.1)) by fun_prop)
  have zero : (U : Measure (C(ℝ,ℝ) × ReverseHistory)) (frontier (T ⁻¹' B)) = 0 := by
    apply measure_mono_null (ct.frontier_preimage_subset B)
    change (Measure.dirac g).prod (μ : Measure ReverseHistory) _ = 0
    rw [Measure.dirac_prod,Measure.map_apply measurable_prodMk_left
      (ct.measurable isClosed_frontier.measurableSet),←Set.preimage_comp]
    have eq : T ∘ Prod.mk g = reverseSplit 1 := by
      funext z
      simp only [Function.comp_apply,T,sub_self,add_zero]
    rw [eq,←Measure.map_apply (reverseSplit_continuous 1).measurable isClosed_frontier.measurableSet]
    exact null
  have H := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' tw zero)
  refine ⟨_,H.congr fun n => ?_⟩
  change ((Measure.dirac (u n)).prod (P n : Measure ReverseHistory) (T ⁻¹' B)).toReal = _
  rw [Measure.dirac_prod,Measure.map_apply measurable_prodMk_left (ct.measurable mb),
    measureReal_def,ProbabilityMeasure.map_apply' _
      (reverseAt_continuous 0).measurable.aemeasurable (terminalTest_meas ..)]
  congr 2
  ext z
  simp only [Set.mem_preimage,T,B,reverseAccept,mem_ofPred_eq,reverseSplit,initialSplit,
    suffixAt,reverseAt,terminalTest]
  refine forall_congr' fun t => forall_congr' fun _ => ?_
  simp [reverseRows]
  constructor <;> intro h <;> linarith

#print axioms WindowHistories.moving_compact_price
end KiwiLean.R033
