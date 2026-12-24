import KiwiLean.R192.FinitePoissonSplit
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FunProp

/-!
# R192 §1: Laplace functional of one finite Poisson piece

The sample consists of an independent Poisson count and a countable
iid list of marks. Only the first count-many marks are used. The
function below is the genuine Laplace transform of this sample,
justified by the finite iid product and the Poisson generating
function. Passing from finite pieces to a sigma-finite intensity
is a separate limiting step.
-/

set_option autoImplicit false

open Filter MeasureTheory Set ProbabilityTheory
open scoped NNReal

namespace KiwiLean.R192.FiniteMarkedPoisson

variable {E : Type*} [MeasurableSpace E]

/-- A countable iid list of marks of law ν. -/
noncomputable def marksLaw (ν : Measure E) [IsProbabilityMeasure ν] : Measure (ℕ → E) :=
  Measure.infinitePi (fun _ : ℕ => ν)

instance (ν : Measure E) [IsProbabilityMeasure ν] : IsProbabilityMeasure (marksLaw ν) := by
  unfold marksLaw
  infer_instance

/-- Independent count and list, with their real Mathlib laws. -/
noncomputable def sampleLaw (r : ℝ≥0) (ν : Measure E) [IsProbabilityMeasure ν] :
    Measure (ℕ × (ℕ → E)) :=
  (poissonMeasure r).prod (marksLaw ν)

instance (r : ℝ≥0) (ν : Measure E) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (sampleLaw r ν) := by
  unfold sampleLaw
  infer_instance

/-- The contribution made by the marks actually selected by the count. -/
def markedSum (g : E → ℝ) (sample : ℕ × (ℕ → E)) : ℝ :=
  ∑ i ∈ Finset.range sample.1, g (sample.2 i)

theorem measurable_markedSum {g : E → ℝ} (hg : Measurable g) : Measurable (markedSum g) := by
  apply measurable_from_prod_countable_right
  intro n
  change Measurable (fun y : ℕ → E => ∑ i ∈ Finset.range n, g (y i))
  exact Finset.measurable_sum (Finset.range n) fun i _ => hg.comp (measurable_pi_apply i)

private theorem marks_indep (ν : Measure E) [IsProbabilityMeasure ν] :
    iIndepFun (fun i : ℕ => (fun x : ℕ → E => x i)) (marksLaw ν) := by
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (by fun_prop), Measure.map_id']
  have mapped : (fun i : ℕ => (marksLaw ν).map (fun x => x i)) = fun _ => ν :=
    funext fun i => (measurePreserving_eval_infinitePi (fun _ : ℕ => ν) i).map_eq
  rw [mapped]
  rfl

private theorem integral_exp_fixed_count (ν : Measure E) [IsProbabilityMeasure ν]
    {g : E → ℝ} (hg : Measurable g) (n : ℕ) :
    (∫ x : ℕ → E, Real.exp (-(markedSum g (n, x))) ∂(marksLaw ν)) =
      (∫ a, Real.exp (-(g a)) ∂ν) ^ n := by
  have hMeas : Measurable (fun a => Real.exp (-(g a))) := Real.measurable_exp.comp hg.neg
  have hIndep := iIndepFun.precomp (g := (fun i : Fin n => (i : ℕ))) Fin.val_injective (marks_indep ν)
  have term (i : Fin n) :
      (∫ x : ℕ → E, Real.exp (-(g (x i))) ∂marksLaw ν) = ∫ a, Real.exp (-(g a)) ∂ν := by
    have mp : MeasurePreserving (fun x : ℕ → E => x i) (marksLaw ν) ν :=
      measurePreserving_eval_infinitePi (fun _ : ℕ => ν) (i : ℕ)
    have mapped : AEStronglyMeasurable (fun a => Real.exp (-(g a)))
        ((marksLaw ν).map (fun x : ℕ → E => x i)) := by
      rw [mp.map_eq]
      exact hMeas.aestronglyMeasurable
    rw [← integral_map mp.measurable.aemeasurable mapped, mp.map_eq]
  calc
    _ = ∫ x : ℕ → E, ∏ i : Fin n, Real.exp (-(g (x i))) ∂marksLaw ν := by
      apply integral_congr_ae
      exact ae_of_all _ fun x => by
        change Real.exp (-(markedSum g (n,x))) = ∏ i : Fin n, Real.exp (-(g (x i)))
        rw [markedSum, Fin.prod_univ_eq_prod_range (fun i => Real.exp (-(g (x i)))) n,
          ← Real.exp_sum, Finset.sum_neg_distrib]
    _ = ∏ i : Fin n, ∫ x : ℕ → E, Real.exp (-(g (x i))) ∂marksLaw ν := by
      exact hIndep.integral_fun_prod_comp (fun i => (measurable_pi_apply (i : ℕ)).aemeasurable)
        (fun _ => hMeas.aestronglyMeasurable)
    _ = _ := by
      simp only [term, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The exact Laplace functional on the finite-intensity sample
space, for a nonnegative observable of the marks. -/
theorem laplace_sampleLaw (r : ℝ≥0) (ν : Measure E) [IsProbabilityMeasure ν]
    {g : E → ℝ} (measurable : Measurable g) (nonnegative : ∀ a, 0 ≤ g a) :
    (∫ x, Real.exp (-(markedSum g x)) ∂sampleLaw r ν) =
      Real.exp ((r : ℝ) * ((∫ a, Real.exp (-(g a)) ∂ν) - 1)) := by
  have bound (x : ℕ × (ℕ → E)) : ‖Real.exp (-(markedSum g x))‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    exact neg_nonpos.mpr (Finset.sum_nonneg (fun _ _ => nonnegative _))
  have integrable : Integrable (fun x => Real.exp (-(markedSum g x))) (sampleLaw r ν) :=
    (integrable_const (1 : ℝ)).mono'
      ((Real.measurable_exp.comp (measurable_markedSum measurable).neg).aestronglyMeasurable)
      (ae_of_all _ bound)
  rw [sampleLaw] at integrable ⊢
  rw [integral_prod _ integrable]
  simp only [integral_exp_fixed_count ν measurable, FinitePoissonSplit.integral_power_poisson]

/-- Laplace functional in the usual intensity-integral form. -/
theorem laplace_sampleLaw_intensity (r : ℝ≥0) (ν : Measure E) [IsProbabilityMeasure ν]
    {g : E → ℝ} (measurable : Measurable g) (nonnegative : ∀ a, 0 ≤ g a) :
    (∫ x, Real.exp (-(markedSum g x)) ∂sampleLaw r ν) =
      Real.exp (-(r : ℝ) * (∫ a, 1 - Real.exp (-(g a)) ∂ν)) := by
  have bounded : Integrable (fun a => Real.exp (-(g a))) ν :=
    (integrable_const (1 : ℝ)).mono' ((Real.measurable_exp.comp measurable.neg).aestronglyMeasurable)
      (ae_of_all _ fun a => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
        exact neg_nonpos.mpr (nonnegative _))
  have one : (∫ _ : E, (1 : ℝ) ∂ν) = 1 := by simp
  rw [laplace_sampleLaw r ν measurable nonnegative, integral_sub (integrable_const 1) bounded, one]
  congr 1
  ring

end KiwiLean.R192.FiniteMarkedPoisson
