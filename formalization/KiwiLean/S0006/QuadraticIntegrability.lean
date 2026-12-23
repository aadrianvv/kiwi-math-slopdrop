import KiwiLean.S0006.GramJoint
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-! Conditional trace and integrability of inverse-Gram quadratic forms under
centered independent coordinate observations; integrated Young comparison for
a perturbation of these observations. The product-mean identity requires
only an integrable trace, not separate moment hypotheses for all entries. -/

namespace KiwiLean.S0006
open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators Matrix
variable {ι Ω F : Type*} [Fintype ι] [MeasurableSpace Ω]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Product integrability, also off the diagonal, before any centering assumption. -/
theorem iid_coord_prod_integrable (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → ℝ)
    (hf : Integrable f μ) (hf2 : Integrable (fun x => f x ^ 2) μ) (i j : ι) :
    Integrable (fun v : ι → Ω => f (v i)*f (v j)) (Measure.pi (fun _ => μ)) := by
  by_cases h : i=j
  · subst j
    simpa only [sq] using (integrable_comp_eval (μ := fun _ : ι => μ) (i := i) hf2)
  · have iid := iIndepFun_pi (X := fun _ : ι => f) (μ := fun _ => μ) (fun _ => hf.aemeasurable)
    exact (iid.indepFun h).integrable_mul (integrable_comp_eval (μ := fun _ : ι => μ) (i := i) hf)
      (integrable_comp_eval (μ := fun _ : ι => μ) (i := j) hf)

theorem iid_quadratic_trace (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → ℝ)
    (hf : Integrable f μ) (hf2 : Integrable (fun x => f x ^ 2) μ) (h0 : (∫ x, f x ∂μ)=0)
    (A : Matrix ι ι ℝ) :
    (∫ v : ι → Ω, (fun i => f (v i)) ⬝ᵥ (A *ᵥ (fun i => f (v i))) ∂Measure.pi (fun _ => μ)) =
      (∫ x, f x^2 ∂μ) * ∑ i, A i i := by
  classical
  let P := Measure.pi (fun _ : ι => μ)
  let X (i : ι) (v : ι → Ω) := f (v i)
  have iid : iIndepFun X P := iIndepFun_pi (X := fun _ : ι => f) (μ := fun _ => μ) (fun _ => hf.aemeasurable)
  have intX (i : ι) : Integrable (X i) P := integrable_comp_eval (μ := fun _ : ι => μ) (i := i) hf
  have intXX (i j : ι) : Integrable (fun v => X i v * X j v) P :=
    iid_coord_prod_integrable μ f hf hf2 i j
  have EXX (i j : ι) : (∫ v, X i v*X j v ∂P) = if i=j then ∫ x, f x^2 ∂μ else 0 := by
    by_cases h : i=j
    · subst j
      rw [ite_eq_left rfl]
      change (∫ v : ι→Ω, f (v i) * f (v i) ∂P) = _
      simpa only [sq] using (integral_comp_eval (μ:=fun _ : ι => μ) (i:=i) hf2.aestronglyMeasurable)
    · rw [ite_eq_right h]
      have hIX := (iid.indepFun h).integral_fun_mul_eq_mul_integral (intX i).aestronglyMeasurable (intX j).aestronglyMeasurable
      have EX (a : ι) : (∫ v, X a v ∂P) = 0 := (integral_comp_eval (μ := fun _ : ι => μ) (i:=a) hf.aestronglyMeasurable).trans h0
      simpa only [EX, mul_zero] using hIX
  have HH (v : ι → Ω) :
      (fun i => f (v i)) ⬝ᵥ (A *ᵥ (fun i => f (v i))) = ∑ i, ∑ j, A i j*(X i v*X j v) := by
    simp only [Matrix.mulVec,dotProduct,Finset.mul_sum,X]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    ring
  have row (i : ι) : (∫ v, ∑ j, A i j*(X i v*X j v) ∂P) = A i i*(∫ x, f x^2 ∂μ) := by
    rw [integral_finsetSum _ (fun j _ => (intXX i j).const_mul (A i j))]
    simp_rw [integral_const_mul,EXX]
    simp [mul_ite]
  simp_rw [HH]
  change (∫ v, ∑ i, ∑ j, A i j*(X i v*X j v) ∂P) = _
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => (intXX i j).const_mul (A i j)))]
  simp_rw [row]
  rw [← Finset.sum_mul, mul_comm]

variable [DecidableEq ι]

theorem iid_inverseGramQ_mean (w : ι → F) (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → ℝ)
    (hf : Integrable f μ) (hf2 : Integrable (fun x => f x ^ 2) μ) (h0 : (∫ x, f x ∂μ)=0) :
    (∫ v : ι → Ω, inverseGramQ w (fun i => f (v i)) ∂Measure.pi (fun _ => μ)) =
      (∫ x, f x^2 ∂μ) * ∑ i, (Matrix.gram ℝ w)⁻¹ i i :=
  iid_quadratic_trace μ f hf hf2 h0 _

end KiwiLean.S0006
#print axioms KiwiLean.S0006.iid_inverseGramQ_mean

namespace KiwiLean.S0006
open MeasureTheory Matrix
open scoped BigOperators InnerProductSpace Matrix
variable {ι Ω F : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem inverseGramQ_young (w : ι → F) (hw : LinearIndependent ℝ w) (h δ : ι → ℝ)
    {a : ℝ} (ha : 0 < a) :
    |inverseGramQ w (h+δ) - inverseGramQ w h| ≤
      a*inverseGramQ w h + (1+a⁻¹)*inverseGramQ w δ := by
  let Z (v : ι → ℝ) : F := ∑ i, (((Matrix.gram ℝ w)⁻¹ *ᵥ v) i) • w i
  have rep (v : ι → ℝ) : inverseGramQ w v = ‖Z v‖^2 := (inverseGramQ_norm w hw v).symm
  have hadd : Z (h+δ) = Z h + Z δ := by
    simp [Z,Matrix.mulVec_add,add_smul,Finset.sum_add_distrib]
  rw [rep,rep,rep,hadd,norm_add_sq_real]
  have hi := abs_le.mp (abs_real_inner_le_norm (Z h) (Z δ))
  have young : 2*‖Z h‖*‖Z δ‖ ≤ a*‖Z h‖^2+a⁻¹*‖Z δ‖^2 := by
    apply (le_of_mul_le_mul_left _ ha : _ ≤ _)
    have hsq := sq_nonneg (a*‖Z h‖-‖Z δ‖)
    calc a * (2 * ‖Z h‖ * ‖Z δ‖) ≤ a^2 * ‖Z h‖^2 + ‖Z δ‖^2 := by nlinarith
         _ = a * (a * ‖Z h‖^2 + a⁻¹ * ‖Z δ‖^2) := by field_simp [ha.ne']
  apply abs_le.mpr
  constructor <;> nlinarith only [young,hi.1,hi.2,sq_nonneg ‖Z δ‖]

theorem mean_inverseGramQ_young [MeasurableSpace Ω] (μ : Measure Ω)
    (w : Ω → ι → F) (h δ : Ω → ι → ℝ) (hw : ∀ᵐ ω ∂μ, LinearIndependent ℝ (w ω))
    (hQ : Integrable (fun ω => inverseGramQ (w ω) (h ω)) μ)
    (hN : Integrable (fun ω => inverseGramQ (w ω) (δ ω)) μ) {a : ℝ} (ha : 0<a) :
    (∫ ω, |inverseGramQ (w ω) (h ω + δ ω) - inverseGramQ (w ω) (h ω)| ∂μ) ≤
      a*(∫ ω, inverseGramQ (w ω) (h ω) ∂μ) +
        (1+a⁻¹)*(∫ ω, inverseGramQ (w ω) (δ ω) ∂μ) := by
  calc _ ≤ ∫ ω, a*inverseGramQ (w ω) (h ω) + (1+a⁻¹)*inverseGramQ (w ω) (δ ω) ∂μ := by
          apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _) ((hQ.const_mul a).add (hN.const_mul _))
          filter_upwards [hw] with ω hω
          exact inverseGramQ_young _ hω _ _ ha
       _ = _ := by
          rw [integral_add (f := fun ω => a*inverseGramQ (w ω) (h ω))
            (g := fun ω => (1+a⁻¹)*inverseGramQ (w ω) (δ ω))
            (hQ.const_mul _) (hN.const_mul _),integral_const_mul,integral_const_mul]

theorem mean_inverseGramQ_relative [MeasurableSpace Ω] (μ : Measure Ω)
    (w : Ω → ι → F) (h δ : Ω → ι → ℝ) (hw : ∀ᵐ ω ∂μ, LinearIndependent ℝ (w ω))
    (hQ : Integrable (fun ω => inverseGramQ (w ω) (h ω)) μ)
    (hN : Integrable (fun ω => inverseGramQ (w ω) (δ ω)) μ) {c : ℝ} (hc : 0<c)
    (hsmall : (∫ ω, inverseGramQ (w ω) (δ ω) ∂μ) ≤ c*(∫ ω, inverseGramQ (w ω) (h ω) ∂μ)) :
    (∫ ω, |inverseGramQ (w ω) (h ω + δ ω) - inverseGramQ (w ω) (h ω)| ∂μ) ≤
      (2*Real.sqrt c+c)*(∫ ω, inverseGramQ (w ω) (h ω) ∂μ) := by
  let a := Real.sqrt c
  have ha : 0<a := Real.sqrt_pos.mpr hc
  have ha2 : a^2=c := Real.sq_sqrt hc.le
  calc _ ≤ _ := mean_inverseGramQ_young μ w h δ hw hQ hN ha
       _ ≤ a*(∫ ω, inverseGramQ (w ω) (h ω) ∂μ) +
            (1+a⁻¹)*(c*(∫ ω, inverseGramQ (w ω) (h ω) ∂μ)) := by gcongr
       _ = _ := by
            change _ = (2*a+c)*_
            rw [← ha2]
            field_simp [ha.ne']; ring

end KiwiLean.S0006
#print axioms KiwiLean.S0006.mean_inverseGramQ_young
#print axioms KiwiLean.S0006.mean_inverseGramQ_relative

namespace KiwiLean.S0006
open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix BigOperators
variable {ι Ω F : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem integrable_iid_inverseGramQ [MeasurableSpace Ω] (w : ι → F)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → ℝ)
    (hf : Integrable f μ) (hf2 : Integrable (fun x => f x^2) μ) :
    Integrable (fun x : ι→Ω => inverseGramQ w (fun i => f (x i))) (Measure.pi (fun _=>μ)) := by
  let P := Measure.pi (fun _ : ι=>μ)
  let X (i : ι) (v : ι→Ω) := f (v i)
  have intXX (i j : ι) : Integrable (fun v => X i v*X j v) P :=
    iid_coord_prod_integrable μ f hf hf2 i j
  let A := (Matrix.gram ℝ w)⁻¹
  change Integrable (fun v : ι→Ω => ∑ i, X i v * (∑ j, A i j * X j v)) P
  simp_rw [Finset.mul_sum]
  apply integrable_finsetSum
  intro i _
  apply integrable_finsetSum
  intro j _
  apply ((intXX i j).const_mul (A i j)).congr
  apply Filter.Eventually.of_forall
  intro v
  change A i j*(X i v*X j v)=X i v*(A i j*X j v)
  ring

theorem iid_inverseGramQ_product_mean [MeasurableSpace Ω] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology F] (W : Measure (ι→F)) [SFinite W] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ω→ℝ) (hfM : Measurable f) (hf : Integrable f μ) (hf2 : Integrable (fun x=>f x^2) μ)
    (h0 : (∫ x, f x ∂μ)=0) (hT : Integrable (fun w : ι→F => ∑ i, (Matrix.gram ℝ w)⁻¹ i i) W) :
    let P := W.prod (Measure.pi (fun _ : ι=>μ))
    let Q := fun p : (ι→F)×(ι→Ω) => inverseGramQ p.1 (fun i=>f (p.2 i))
    Integrable Q P ∧ (∫ p, Q p ∂P) =
      (∫ x, f x^2 ∂μ) * ∫ w : ι→F, ∑ i, (Matrix.gram ℝ w)⁻¹ i i ∂W := by
  let Y := Measure.pi (fun _ : ι=>μ)
  let Q := fun p : (ι→F)×(ι→Ω) => inverseGramQ p.1 (fun i=>f (p.2 i))
  have hm : Measurable Q := measurable_inverseGramQ_joint.comp
    (measurable_fst.prodMk (Measurable.of_eval fun i => hfM.comp ((measurable_pi_apply i).comp measurable_snd)))
  have ht (w : ι→F) : (∫ v, Q (w,v) ∂Y) = (∫ x, f x^2 ∂μ)*∑ i, (Matrix.gram ℝ w)⁻¹ i i :=
    iid_inverseGramQ_mean w μ f hf hf2 h0
  have hpos (p : (ι→F)×(ι→Ω)) : 0 ≤ Q p := inverseGramQ_nonneg_all _ _
  have normQ (w : ι→F) (v : ι→Ω) : ‖Q (w,v)‖ = Q (w,v) := Real.norm_of_nonneg (hpos _)
  have hQ : Integrable Q (W.prod Y) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    constructor
    · exact Filter.Eventually.of_forall fun w => integrable_iid_inverseGramQ w μ f hf hf2
    · simp_rw [normQ,ht]
      exact hT.const_mul _
  refine ⟨hQ,?_⟩
  change (∫ p, Q p ∂(W.prod Y)) = _
  rw [integral_prod _ hQ]
  simp_rw [ht]
  rw [integral_const_mul]

end KiwiLean.S0006
#print axioms KiwiLean.S0006.iid_inverseGramQ_product_mean
