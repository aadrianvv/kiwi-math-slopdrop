import KiwiLean.P5d.FiniteGaussian
import KiwiLean.P5d.ResamplePi

/-! A one-coordinate shift bound iterated over a finite active set. -/
namespace KiwiLean.P5d.Smooth
open MeasureTheory
noncomputable section

variable {E I : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [Fintype I] [DecidableEq I]

def productLaw (G : ProbabilityMeasure E) : Measure (I → E) :=
  Measure.pi (fun _ : I ↦ (G : Measure E))

omit [DecidableEq I] in
private theorem integrable_shifted (G : ProbabilityMeasure E) (f : (I → E) → ℝ)
    (hf : Measurable f) {B : ℝ} (h0 : ∀ z, 0 ≤ f z) (h1 : ∀ z, f z ≤ B)
    (v : I → E) : Integrable (fun z ↦ f (z+v)) (productLaw G) := by
  let _ : IsProbabilityMeasure (productLaw (I := I) G) :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : I ↦ (G : Measure E)))
  exact Integrable.of_bound (hf.comp (by fun_prop)).aestronglyMeasurable B
    (Filter.Eventually.of_forall fun z ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (h0 (z+v))]
      exact h1 (z+v))

omit [NormedAddCommGroup E] [BorelSpace E] in
private theorem resample (G : ProbabilityMeasure E) (i : I) (f : (I → E) → ℝ)
    (hf : Integrable f (productLaw G)) :
    (∫ z, f z ∂productLaw G) =
      ∫ z, ∫ y, f (Function.update z i y) ∂(G : Measure E) ∂productLaw G := by
  let μ : I → ProbabilityMeasure E := fun _ ↦ G
  have he : Function.update μ i G = μ := Function.update_eq_self _ _
  have ht : Integrable f (Measure.pi fun j ↦ (Function.update μ i G j : Measure E)) := by
    rwa [he]
  simpa only [he, productLaw, μ] using integral_replaceCoord μ i G f ht

theorem sparse_shift (G : ProbabilityMeasure E) {B a b D : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hD : 0 ≤ D)
    (hs : ∀ u : E, ‖u‖ ≤ D → ∀ g : E → ℝ, Measurable g →
      (∀ z, 0 ≤ g z) → (∀ z, g z ≤ B) →
      (∫ z, g (z+u) ∂(G : Measure E)) ≤ (1+a) * (∫ z, g z ∂(G : Measure E)) + b)
    (v : I → E) (J : Finset I) (hj : ∀ i ∉ J, v i = 0) (hv : ∀ i, ‖v i‖ ≤ D)
    (hc : (J.card:ℝ)*a ≤ 1/2) (f : (I → E) → ℝ) (hf : Measurable f)
    (h0 : ∀ z, 0 ≤ f z) (h1 : ∀ z, f z ≤ B) :
    (∫ z, f (z+v) ∂productLaw G) ≤
      (1+2*J.card*a)*(∫ z, f z ∂productLaw G)+2*J.card*b := by
  let ρ := productLaw (I := I) G
  let _ : IsProbabilityMeasure ρ :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : I ↦ (G : Measure E)))
  have hp : (0:ℝ) ≤ ∫ z, f z ∂ρ := integral_nonneg h0
  induction J using Finset.induction_on generalizing v with
  | empty =>
      have hz : v = 0 := funext fun i ↦ hj i (Finset.notMem_empty i)
      simp [hz]
  | insert i J hi ih =>
      let w := Function.update v i 0
      have hw : ∀ j ∉ J, w j = 0 := by
        intro j hj'
        by_cases he : j = i
        · subst j
          simp [w]
        · exact (Function.update_of_ne he _ _).trans
            (hj j (by simp [he, hj']))
      have hw' : ∀ j, ‖w j‖ ≤ D := by
        intro j
        by_cases he : j = i
        · subst j
          simpa [w] using hD
        · simpa [w, Function.update_of_ne he] using hv j
      have hc' : (J.card:ℝ)*a ≤ 1/2 := by
        rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one] at hc
        nlinarith
      have hn := ih w hw hw' hc'
      have hi' (q : I → E) := integrable_shifted G f hf h0 h1 q
      have hA : (∫ z, f (z+v) ∂ρ) ≤ (1+a) * (∫ z, f (z+w) ∂ρ) + b := by
        rw [resample G i (fun z ↦ f (z+v)) (hi' v),
          resample G i (fun z ↦ f (z+w)) (hi' w)]
        have hprod (q : I → E) : Integrable
            (fun z ↦ ∫ y, f (Function.update z i y+q) ∂(G : Measure E)) ρ := by
          let μ : I → ProbabilityMeasure E := fun _ ↦ G
          let m := measurePreserving_replaceCoord μ i G
          have he : Function.update μ i G = μ := Function.update_eq_self _ _
          have ht : Integrable (fun z ↦ f (z+q))
              (Measure.pi fun j ↦ (Function.update μ i G j : Measure E)) := by
            rw [he]
            exact hi' q
          exact ((m.integrable_comp ht.aestronglyMeasurable).mpr ht).integral_prod_left
        rw [← show (∫ z, (1+a) * (∫ y, f (Function.update z i y+w) ∂(G : Measure E)) + b ∂ρ) =
            (1+a) * (∫ z, ∫ y, f (Function.update z i y+w) ∂(G : Measure E) ∂ρ) + b by
          rw [integral_add ((hprod w).const_mul _) (integrable_const b),
            integral_const_mul, integral_const]
          simp]
        apply integral_mono (hprod v) (((hprod w).const_mul _).add (integrable_const b))
        intro z
        let g (y : E) := f (Function.update z i y + w)
        have hm : Measurable g := hf.comp ((measurable_update z).add_const w)
        have hsplit (y : E) : g (y+v i) = f (Function.update z i y+v) := by
          dsimp only [g]
          apply congrArg f
          funext j
          by_cases he : j = i
          · subst j
            simp [w]
          · simp [w, Function.update_of_ne he]
        change (∫ y, f (Function.update z i y+v) ∂(G : Measure E)) ≤
          (1+a) * (∫ y, g y ∂(G : Measure E)) + b
        simpa only [hsplit] using hs (v i) (hv i) g hm (fun y ↦ h0 _) (fun y ↦ h1 _)
      have hr := mul_le_mul_of_nonneg_left hn (by linarith : 0 ≤ 1+a)
      rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
      refine hA.trans ((show (1+a) * (∫ z, f (z+w) ∂ρ) + b ≤ _ from
        add_le_add hr (le_refl b)).trans ?_)
      have ht : 2 * (J.card:ℝ)*a ≤ 1 := by linarith
      have hs₁ : (1+a)*(1+2*(J.card:ℝ)*a) ≤ 1+2*((J.card:ℝ)+1)*a := by
        nlinarith [mul_le_mul_of_nonneg_right ht ha]
      have hs₂ : (1+a)*(2*(J.card:ℝ)*b)+b ≤ 2*((J.card:ℝ)+1)*b := by
        nlinarith [mul_le_mul_of_nonneg_right ht hb]
      nlinarith only [mul_le_mul_of_nonneg_right hs₁ hp, hs₂]

#print axioms sparse_shift
end
end KiwiLean.P5d.Smooth
