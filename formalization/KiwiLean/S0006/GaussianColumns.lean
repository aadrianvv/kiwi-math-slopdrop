import KiwiLean.S0006.GaussianSchur
import Mathlib.Topology.Instances.Matrix

/-! Independent Gaussian columns are almost surely independent up to the
ambient dimension, and the last diagonal inverse-Gram entry has the exact
reciprocal chi-square law without conditioning on a matrix. -/
namespace KiwiLean.S0006
open MeasureTheory ProbabilityTheory Set Matrix
open scoped ENNReal InnerProductSpace Matrix
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

noncomputable def gaussianColumnLaw (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] (k : ℕ) : Measure (Fin k → F) :=
  Measure.pi (fun _ : Fin k => stdGaussian F)

instance gaussianColumnLaw_probability {k : ℕ} : IsProbabilityMeasure (gaussianColumnLaw F k) := by
  unfold gaussianColumnLaw; infer_instance

lemma gaussianColumnLaw_snoc (k : ℕ) :
    MeasurePreserving (fun p : (Fin k → F) × F => (Fin.snoc p.1 p.2 : Fin (k+1) → F))
      ((gaussianColumnLaw F k).prod (stdGaussian F)) (gaussianColumnLaw F (k+1)) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => F) (Fin.last k)
  have he : MeasurePreserving e (gaussianColumnLaw F (k+1))
      ((stdGaussian F).prod (gaussianColumnLaw F k)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (k+1) => stdGaussian F) (Fin.last k)
  have h := (MeasurePreserving.symm e he).comp (Measure.measurePreserving_swap :
    MeasurePreserving Prod.swap ((gaussianColumnLaw F k).prod (stdGaussian F)) _)
  convert h using 1
  funext p
  change Fin.snoc p.1 p.2 = (Fin.last k).insertNth (α:=fun _ => F) p.2 p.1
  simp

theorem gaussianColumnLaw_linearIndependent (k : ℕ) (hk : k ≤ Module.finrank ℝ F) :
    ∀ᵐ w ∂gaussianColumnLaw F k, LinearIndependent ℝ w := by
  induction k with
  | zero => exact Filter.Eventually.of_forall fun _ => linearIndependent_empty_type
  | succ k ih =>
    have sp := gaussianColumnLaw_snoc (F:=F) k
    have hm : MeasurableSet {w : Fin (k+1) → F | LinearIndependent ℝ w} := isOpen_setOfPred_linearIndependent.measurableSet
    rw [← sp.map_eq,ae_map_iff sp.measurable.aemeasurable hm]
    apply (Measure.ae_prod_iff_ae_ae (p:=fun p : (Fin k→F)×F =>
      LinearIndependent ℝ (Fin.snoc p.1 p.2 : Fin (k+1)→F)) (sp.measurable hm)).2
    filter_upwards [ih (by omega)] with w hw
    let S := Submodule.span ℝ (range w)
    have hs : Module.finrank ℝ S = k := by simpa [S] using finrank_span_eq_card hw
    have hd := S.finrank_add_finrank_orthogonal
    have hg := stdGaussian_ae_notMem_subspace S (by omega)
    filter_upwards [hg] with x hx
    exact hw.finSnoc hx

lemma measurable_inverseGramQ {ι : Type*} [Fintype ι] [DecidableEq ι] (h : ι → ℝ) :
    Measurable (fun w : ι → F => inverseGramQ w h) := by
  let G := fun w : ι → F => Matrix.gram ℝ w
  have hc : Continuous G := continuous_pi fun i => continuous_pi fun j =>
    (continuous_apply i).inner (continuous_apply j)
  have hi : Measurable (fun w => (G w)⁻¹) := by
    simp only [Matrix.inv_def,Ring.inverse_eq_inv]
    exact hc.matrix_det.measurable.inv.smul hc.matrix_adjugate.measurable
  change Measurable (fun w => ∑ i, h i * ∑ j, (G w)⁻¹ i j*h j)
  apply Finset.measurable_fun_sum
  intro i _
  apply Measurable.const_mul
  apply Finset.measurable_fun_sum
  intro j _
  exact (((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hi)).mul_const _)

lemma map_prod_of_const_slices {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y) [SFinite ν]
    (η : Measure Z) (f : X×Y → Z) (hm : Measurable f)
    (h : ∀ᵐ x ∂μ, ν.map (fun y => f (x,y)) = η) : (μ.prod ν).map f = η := by
  ext s hs
  rw [Measure.map_apply hm hs,Measure.prod_apply (hm hs)]
  calc _ = ∫⁻ _ : X, η s ∂μ := by
          apply lintegral_congr_ae
          filter_upwards [h] with x hx
          have hh := congrArg (fun M : Measure Z => M s) hx
          have hmm : Measurable (fun y => f (x,y)) := hm.comp (measurable_const.prodMk measurable_id)
          rw [show Prod.mk x ⁻¹' f ⁻¹' s = (fun y => f (x,y)) ⁻¹' s by ext y; rfl]
          simpa only [Measure.map_apply hmm hs] using hh
       _ = _ := by simp

set_option maxHeartbeats 800000 in
theorem gaussian_inverse_gram_last_law {k : ℕ} (hk : k < Module.finrank ℝ F) :
    (gaussianColumnLaw F (k+1)).map (fun w => inverseGramQ w (Pi.single (Fin.last k) (1:ℝ))) =
      (chiSquaredLaw (Module.finrank ℝ F - k : ℕ)).map (fun t => t⁻¹) := by
  let sn : (Fin k → F) × F → Fin (k+1) → F := fun p => Fin.snoc p.1 p.2
  have sp : MeasurePreserving sn ((gaussianColumnLaw F k).prod (stdGaussian F)) (gaussianColumnLaw F (k+1)) :=
    gaussianColumnLaw_snoc (F:=F) k
  let h := (Pi.single (Fin.last k) (1:ℝ) : Fin (k+1) → ℝ)
  let Q : (Fin (k+1) → F) → ℝ := fun w => inverseGramQ w h
  let ν := (chiSquaredLaw (Module.finrank ℝ F - k : ℕ)).map (fun t => t⁻¹)
  have mq : Measurable Q := measurable_inverseGramQ (F:=F) h
  change (gaussianColumnLaw F (k+1)).map Q = ν
  calc _ = (((gaussianColumnLaw F k).prod (stdGaussian F)).map sn).map Q :=
            congrArg (fun M : Measure (Fin (k+1) → F) => M.map Q) sp.map_eq.symm
       _ = ((gaussianColumnLaw F k).prod (stdGaussian F)).map (Q ∘ sn) := Measure.map_map mq sp.measurable
       _ = ν := by
         apply map_prod_of_const_slices _ _ _ _ (mq.comp sp.measurable)
         filter_upwards [gaussianColumnLaw_linearIndependent (F:=F) k hk.le] with w hw
         exact conditional_inverse_gram_last_law w hw hk

end KiwiLean.S0006
#print axioms KiwiLean.S0006.gaussian_inverse_gram_last_law
