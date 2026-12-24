import KiwiLean.P4a.ShiftKilling

/-! A negative dip still gives a strictly positive transition density
for a deterministic continuous barrier, with distinct endpoint levels. -/
namespace KiwiLean.P4a

open Set Filter MeasureTheory ProbabilityTheory

variable {Ω ι S : Type} [MeasurableSpace Ω] [MeasurableSpace S] [Countable ι]
  {P : Measure Ω} {q : ι → ℝ} {X : Ω → ι → ℝ} {z : Ω → S}

omit [Countable ι] in
theorem WindowRegular.sub_barrier (h : WindowRegular P q X) {b : ℝ → ℝ}
    (hb : Continuous b) :
    WindowRegular P q (fun ω i => X ω i - b (q i)) := by
  intro A hA hcont
  let ψ : (ι → ℝ) → (ι → ℝ) := fun y i => y i - b (q i)
  have hψ : Measurable ψ := Measurable.of_eval fun i => (measurable_pi_apply i).sub_const _
  refine h (ψ ⁻¹' A) (hψ hA) ?_
  intro f hf
  exact hcont (f-b) (hf.sub hb)

theorem moving_window_positive [IsFiniteMeasure P] {μ : Measure S} [IsFiniteMeasure μ]
    {t : ℝ} {b g : ℝ → ℝ} {i j : ι} {r₀ r₁ : S → ℝ}
    (hX : Measurable X) (hz : Measurable z) (hf : EquivalentL2 μ (P.map z))
    (hreg : WindowRegular P q X) (hbc : Continuous b) (hg : Dip t g)
    (hq : ∀ k, q k ∈ Icc 0 t) (hi : q i = 0) (hj : q j = t)
    (h₀ : Measurable r₀) (h₁ : Measurable r₁)
    (hri : ∀ᵐ ω ∂P, X ω i = r₀ (z ω)) (hrj : ∀ᵐ ω ∂P, X ω j = r₁ (z ω))
    (hbi : ∀ᵐ ω ∂P, X ω i ≠ b 0) (hbj : ∀ᵐ ω ∂P, X ω j ≠ b t)
    (hs : ∀ m : ℝ, P.map (fun ω ↦ (z ω,fun k ↦ X ω k + m * g (q k))) ≪
      P.map (fun ω ↦ (z ω,X ω))) :
    EquivalentL2 (μ.restrict ({x | r₀ x < b 0} ∩ {x | r₁ x < b t}))
      ((P.restrict (survive fun ω k => X ω k - b (q k))).map z) := by
  let W := fun ω k => X ω k - b (q k)
  have hW : Measurable W :=
    Measurable.of_eval fun k => ((measurable_pi_apply k).comp hX).sub_const _
  have hD : MeasurableSet ({x | r₀ x < b 0} ∩ {x | r₁ x < b t}) :=
    (measurableSet_lt h₀ measurable_const).inter (measurableSet_lt h₁ measurable_const)
  refine hf.killed (V := fun n => survive (fun ω k => W ω k + (n:ℝ) * g (q k)))
    hz hD ?_ ?_ ?_
  · filter_upwards [hri,hrj,hbi,hbj] with ω hi' hj' hb₀ hb₁ hw
    exact ⟨hi'.symm.trans_lt (lt_of_le_of_ne (sub_nonpos.mp (hi ▸ hw i)) hb₀),
      hj'.symm.trans_lt (lt_of_le_of_ne (sub_nonpos.mp (hj ▸ hw j)) hb₁)⟩
  · filter_upwards [hri,hrj,hg.cover (hreg.sub_barrier hbc) hq hi hj] with ω hi' hj' hc hω
    exact hc (sub_neg.mpr (by rw [hi,hi']; exact hω.1)) (sub_neg.mpr (by rw [hj,hj']; exact hω.2))
  · intro n
    apply survive_ac hz hW (Measurable.of_eval fun k =>
      ((measurable_pi_apply k).comp hW).add_const _) ?_
    let ψ : S × (ι → ℝ) → S × (ι → ℝ) := fun p => (p.1,fun k => p.2 k - b (q k))
    have hm : Measurable ψ := measurable_fst.prodMk
      (Measurable.of_eval fun k => ((measurable_pi_apply k).comp measurable_snd).sub_const _)
    have hh := (hs n).map hm
    have hXX : Measurable (fun ω k => X ω k + (n:ℝ) * g (q k)) :=
      Measurable.of_eval fun k => ((measurable_pi_apply k).comp hX).add_const _
    rw [Measure.map_map hm (hz.prodMk hXX), Measure.map_map hm (hz.prodMk hX)] at hh
    simpa only [ψ, W, Function.comp_def, add_sub_right_comm] using hh

#print axioms WindowRegular.sub_barrier
#print axioms moving_window_positive

end KiwiLean.P4a
