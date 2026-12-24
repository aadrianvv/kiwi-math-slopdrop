import KiwiLean.P4a.CausalMarkov

/-! A stationary Markov realization yields one time-homogeneous future
price, valid against every nonnegative measurable weight of the past. -/
namespace KiwiLean.P4a
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
noncomputable section

variable {Ω U V S T : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace U] [MeasurableSpace V]
    [MeasurableSpace S] {Z : ℝ → Ω → S}

theorem independent_average {X : Ω → U} {Y : Ω → V}
    (hX : Measurable X) (hY : Measurable Y) (hi : IndepFun X Y P)
    {f : U × V → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ ω, f (X ω,Y ω) ∂P) = ∫⁻ ω, ∫⁻ y, f (X ω,y) ∂P.map Y ∂P := by
  rw [← lintegral_map hf (hX.prodMk hY),hi.map_prod_eq_prod_map_map
    hX.aemeasurable hY.aemeasurable,lintegral_prod _ hf.aemeasurable,
    lintegral_map hf.lintegral_prod_right' hX]

abbrev Prior (S : Type) := Iic (0 : ℝ) → S

def prior (Z : ℝ → Ω → S) (s : ℝ) (ω : Ω) (r : Iic (0 : ℝ)) := Z (s+r) ω

theorem prior_meas (hZ : ∀ t, Measurable (Z t)) (s : ℝ) :
    Measurable (prior Z s) := Measurable.of_eval fun _ ↦ hZ _

omit [IsProbabilityMeasure P] in
theorem StationaryState.shift (hs : StationaryState Z P) (s : ℝ) {f : (ℝ → S) → ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ ω, f (fun t ↦ Z (s+t) ω) ∂P) = ∫⁻ ω, f (fun t ↦ Z t ω) ∂P :=
  ((hs s).comp hf).lintegral_eq.symm

variable [Add S] [MeasurableAdd₂ S] [Countable T]

theorem MarkovState.future (hm : MarkovState Z P) (hs : StationaryState Z P)
    (hZ : ∀ t, Measurable (Z t)) (q : T → ℝ) (hq : ∀ i, 0 ≤ q i)
    {F : (T → S) → ℝ≥0∞} (hF : Measurable F) :
    ∃ k : S → ℝ≥0∞, Measurable k ∧ ∀ s : ℝ, ∀ W : Prior S → ℝ≥0∞, Measurable W →
      (∫⁻ ω, W (prior Z s ω) * F (fun i ↦ Z (s+q i) ω) ∂P) =
        ∫⁻ ω, W (prior Z s ω) * k (Z s ω) ∂P := by
  obtain ⟨g,N,hg,hN,hi,he⟩ := hm q hq 0
  simp only [zero_add] at he
  let k (z : S) := ∫⁻ y, F (g z + y) ∂P.map N
  have hk : Measurable k := Measurable.lintegral_prod_right
    (f := fun z y ↦ F (g z+y)) (hF.comp ((hg.comp measurable_fst).add measurable_snd))
  refine ⟨k,hk,fun s W hW ↦ ?_⟩
  let X := history Z 0
  have hX : Measurable X := Measurable.of_eval fun _ ↦ hZ _
  let zero : Iic (0:ℝ) := ⟨0,mem_Iic.mpr le_rfl⟩
  have hw : Measurable (fun z : ℝ → S ↦ W (fun r ↦ z r)) :=
    hW.comp (Measurable.of_eval fun r ↦ measurable_pi_apply (r : ℝ))
  have hl := hs.shift s (hw.mul (hF.comp
    (Measurable.of_eval fun i ↦ measurable_pi_apply (q i))))
  have hr := hs.shift s (hw.mul (hk.comp (measurable_pi_apply 0)))
  change (∫⁻ ω, W (prior Z s ω) * k (Z (s+0) ω) ∂P) =
    ∫⁻ ω, W (X ω) * k (Z 0 ω) ∂P at hr
  rw [add_zero] at hr
  refine hl.trans (Eq.trans ?_ hr.symm)
  let f (z : Prior S × (T → S)) := W z.1 * F (g (z.1 zero) + z.2)
  have hf : Measurable f := (hW.comp measurable_fst).mul
    (hF.comp ((hg.comp ((measurable_pi_apply zero).comp measurable_fst)).add measurable_snd))
  refine Eq.trans ?_ ((independent_average hX hN hi.symm hf).trans ?_)
  · apply lintegral_congr_ae
    filter_upwards [he] with ω hω
    change W (X ω) * F (fun i ↦ Z (q i) ω) = _
    rw [hω]
    rfl
  apply lintegral_congr
  intro ω
  exact lintegral_const_mul (W (X ω)) (hF.comp
    (show Measurable (fun y : T → S ↦ g (Z 0 ω) + y) by fun_prop))

#print axioms MarkovState.future
end
end KiwiLean.P4a
