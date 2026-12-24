import KiwiLean.S0005.Transition
import KiwiLean.S0005.HeatBound
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod

/-! # Integrating the heat semigroup against past occupation products -/
noncomputable section
namespace KiwiLean.S0005
open Set ProbabilityTheory MeasureTheory
set_option autoImplicit false

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {W : ℝ → Ω → ℂ}
  [IsProbabilityMeasure μ]

def heatAt (i : Mode) (s t : ℝ) (z : ℂ) :=
  ∫ w, i.H (z+w) ∂planeNormal (t-s)

private theorem measurable_heatAt (i : Mode) (s : ℝ) :
    Measurable (fun x : ℝ × ℂ => heatAt i s x.1 x.2) := by
  exact (heat_measurable i).comp (measurable_snd.prodMk (measurable_fst.sub measurable_const))

theorem Brownian.at_mem (h : Brownian μ W) (i : Mode) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    MemLp (fun ω => i.H (W s ω)) 2 μ := by
  simpa using (h.terminalBounds i).mem (i.measurable_H.comp h.measurable)
    (m:=2) (by decide) hs

theorem Brownian.at_joint_mem (h : Brownian μ W) (i : Mode) {s : ℝ} (hs : 0 ≤ s) :
    MemLp (fun x : ℝ × Ω => i.H (W x.1 x.2)) 2
      ((volume.restrict (Icc s 1)).prod μ) := by
  have hm := i.measurable_H.comp h.measurable
  have hi := (h.terminalBounds i).on_unit hm 2
  have hj : MemLp (i.H ∘ Function.uncurry W) 2
      ((volume.restrict (Icc (0:ℝ) 1)).prod μ) := by
    rw [← integrable_norm_rpow_iff hm.aestronglyMeasurable (by norm_num) (by norm_num)]
    simpa [Function.comp_def,Function.uncurry] using hi
  exact hj.mono_measure (Measure.prod_mono
    (Measure.restrict_mono (Icc_subset_Icc hs le_rfl) le_rfl) le_rfl)

private theorem heat_dom (h : Brownian μ W) (i : Mode)
    {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    ∃ g : Ω → ℝ, MemLp g 2 μ ∧ ∀ t ∈ Icc s 1, ∀ ω, ‖heatAt i s t (W s ω)‖ ≤ ‖g ω‖ := by
  obtain ⟨C,_,hb⟩ := heat_bound i
  let j : Mode := ⟨i.p,0⟩
  have he (z : ℂ) : ‖j.H z‖ = ‖z‖^(2*i.p) := by
    simp [j,Mode.H,harmonic]
  refine ⟨_, ((memLp_const (1:ℝ)).add (h.at_mem j hs).norm).const_mul C, ?_⟩
  intro t ht ω
  simp only [Pi.add_apply,he,Real.norm_eq_abs]
  exact (hb _ _ ⟨sub_nonneg.mpr ht.1,sub_le_self t hs.1 |>.trans ht.2⟩).trans (le_abs_self _)

theorem Brownian.heat_mem (h : Brownian μ W) (i : Mode)
    {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    MemLp (fun ω => heatAt i s 1 (W s ω)) 2 μ := by
  obtain ⟨g,hg,hb⟩ := heat_dom h i hs
  exact hg.of_le ((measurable_heatAt i s).comp
    (measurable_const.prodMk (h.at_meas s))).aestronglyMeasurable
    (Filter.Eventually.of_forall (hb 1 ⟨hs.2,le_rfl⟩))

private theorem heat_joint_mem (h : Brownian μ W) (i : Mode)
    {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    MemLp (fun x : ℝ × Ω => heatAt i s x.1 (W s x.2)) 2
      ((volume.restrict (Icc s 1)).prod μ) := by
  obtain ⟨g,hg,hb⟩ := heat_dom h i hs
  have hm := (measurable_heatAt i s).comp
    (measurable_fst.prodMk ((h.at_meas s).comp measurable_snd))
  refine (hg.comp_snd _).of_le hm.aestronglyMeasurable ?_
  have hp : MeasurePreserving Prod.fst ((volume.restrict (Icc s 1)).prod μ)
      (volume.restrict (Icc s 1)) := measurePreserving_fst
  filter_upwards [hp.quasiMeasurePreserving.ae (ae_restrict_mem measurableSet_Icc)] with x hx
  exact hb _ hx _

theorem Brownian.heat_pair (h : Brownian μ W) (i a : Mode) (I : List Mode)
    {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    (∫ ω, (∫ t in Icc s 1, i.H (W t ω)) * (Observations.atTime W s).raw a I ω ∂μ) =
      ∫ ω, (∫ t in Icc s 1, heatAt i s t (W s ω)) *
        (Observations.atTime W s).raw a I ω ∂μ := by
  let R := (Observations.atTime W s).raw a I
  let ν := volume.restrict (Icc s 1)
  have hr := (h.raw_mem a I hs).comp_snd ν
  have hL : Integrable (Function.uncurry fun t ω => i.H (W t ω) * R ω) (ν.prod μ) :=
    (h.at_joint_mem i hs.1).integrable_mul hr
  have hR : Integrable (Function.uncurry fun t ω => heatAt i s t (W s ω) * R ω) (ν.prod μ) :=
    (heat_joint_mem h i hs).integrable_mul hr
  simp_rw [← integral_mul_const]
  rw [← integral_integral_swap hL,← integral_integral_swap hR]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    (ae_restrict_of_ae (show ∀ᵐ t ∂(volume : Measure ℝ), t ≠ s by simp [ae_iff]))] with t ht he
  exact h.transition i a I hs.1 (lt_of_le_of_ne ht.1 (Ne.symm he)) ht.2

#print axioms Brownian.heat_pair
end KiwiLean.S0005
