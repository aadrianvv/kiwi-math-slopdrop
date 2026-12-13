import KiwiLean.P4a.InitialMode
import KiwiLean.P4a.BarrierShift
import KiwiLean.P4a.WindowGrid

/-! The translated prehistory weight is a fixed measurable function
of the state history, square integrable and supported on negative states.
It works for all subsequent countable grids simultaneously. -/
namespace KiwiLean.P4a
open Set MeasureTheory ProbabilityTheory Filter Real Isonormal
open scoped ENNReal RealInnerProductSpace
noncomputable section

variable {Ω S ι : Type} [MeasurableSpace Ω] [MeasurableSpace S] {P : Measure Ω}
    {J : Paired →ₗᵢ[ℝ] (Lp ℝ 2 P)} {H : ℝ} {h₀ : 0 < H} {h₁ : H < 1}
    {Z : ℝ → Ω → S} {g : S → ℝ} [Countable ι]

theorem InitialMode.prior_tilt (h : InitialMode J h₀ h₁ Z)
    (hJ : ∀ x, HasLaw ⇑(J x) (gaussianReal 0 (‖x‖₊^2)) P)
    (hg : Measurable g) (he : ∀ s, ⇑(J (lampertiLoad h₀ h₁ s)) =ᵐ[P] g ∘ Z s)
    (p : ι → ℝ) (hp : ∀ i, p i ≤ 0) {i₀ : ι} (hz : p i₀ = 0) :
    ∃ W : Prior S → ℝ, Measurable W ∧ (∀ z, 0 ≤ W z) ∧
      MemLp (fun ω ↦ W (prior Z 0 ω)) 2 P ∧
      (∀ ω, W (prior Z 0 ω) ≠ 0 → g (Z 0 ω) ≤ 0) ∧
      ∀ {κ : Type} [Countable κ] (q : κ → ℝ), (∀ j, 0 ≤ q j) →
      P {ω | (∀ i, J (lampertiLoad h₀ h₁ (p i)) ω ≤ exp (-(H*p i))) ∧
        (∀ j, J (lampertiLoad h₀ h₁ (q j)) ω ≤ exp (-(H*q j)))} =
        ∫⁻ ω in window Z g q 0, ENNReal.ofReal (W (prior Z 0 ω)) ∂P := by
  obtain ⟨b,a,r,hb,hr,hr',hd⟩ := h
  let t (i : ι) : Iic (0:ℝ) := ⟨p i,hp i⟩
  let z₀ : Iic (0:ℝ) := ⟨0,mem_Iic.mpr le_rfl⟩
  let u := fun i ↦ lampertiLoad h₀ h₁ (p i)
  let d := fun i ↦ exp (-(H*p i)) + a * ⟪u i,b⟫
  let A := {z : Prior S | ∀ i, g (z (t i)) ≤ d i}
  let B := {ω | ∀ i, J (u i) ω ≤ d i}
  let W := A.indicator (fun z ↦ tilt a (r (z z₀)))
  have ha : MeasurableSet A := by
    simp only [A,ofPred_forall]
    exact MeasurableSet.iInter fun i ↦
      measurableSet_le (hg.comp (measurable_pi_apply (t i))) measurable_const
  have he' : (fun ω ↦ W (prior Z 0 ω)) =ᵐ[P] B.indicator (fun ω ↦ tilt a (J b ω)) := by
    filter_upwards [hr',ae_all_iff.mpr (fun i ↦ he (p i))] with ω hh hω
    have hab : prior Z 0 ω ∈ A ↔ ω ∈ B := by
      simp only [A,B,mem_ofPred_eq,prior,t,zero_add,u,hω,Function.comp_apply]
    by_cases hB : ω ∈ B
    · simp only [W,indicator_of_mem (hab.mpr hB),indicator_of_mem hB,prior,z₀,
        zero_add,hh,Function.comp_apply]
    simp only [W,indicator_of_notMem (mt hab.mp hB),indicator_of_notMem hB]
  refine ⟨W,((tilt_meas _).comp (hr.comp (measurable_pi_apply _))).indicator ha,
    fun z ↦ indicator_nonneg (fun _ _ ↦ (exp_pos _).le) _,?_,?_,?_⟩
  · exact ((tilt_L2 (eval_meas J b) (standard_coord hJ hb) a).indicator
      (barrier_meas J u d).nullMeasurableSet).ae_eq he'.symm
  · intro ω hw
    have hA : prior Z 0 ω ∈ A := by
      by_contra hn
      exact hw (indicator_of_notMem hn _)
    have hh := hA i₀
    simp only [prior,t,d,u,hz,zero_add,hd 0 le_rfl,add_neg_cancel] at hh
    exact hh
  intro κ _ q hq
  have hh := barrier_tilt hJ hb u (fun j ↦ lampertiLoad h₀ h₁ (q j)) a
    (fun i ↦ exp (-(H*p i))) (fun j ↦ exp (-(H*q j))) (fun j ↦ hd _ (hq j))
  refine hh.trans ?_
  have hw := window_eq he q 0
  simp only [zero_add] at hw
  rw [Measure.restrict_congr_set hw]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae he'] with ω hω
  rw [hω]
  change B.indicator _ ω = _
  by_cases hB : ω ∈ B
  · rw [indicator_of_mem hB,indicator_of_mem hB]
  rw [indicator_of_notMem hB,indicator_of_notMem hB,ENNReal.ofReal_zero]

#print axioms InitialMode.prior_tilt
end
end KiwiLean.P4a
