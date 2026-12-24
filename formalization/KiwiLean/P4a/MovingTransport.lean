import KiwiLean.P4a.MovingOriginal

/-! Equality of all tested probabilities for an arbitrary realization
on nonnegative times. The observation set and the barrier need not be
measurable: use a countable dense subset of their joint graph. -/
namespace KiwiLean.P4a.Moving
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b
open scoped NNReal
noncomputable section

universe u v
variable {H : ℝ} {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ}

private theorem fbm_cov (F : FBM H) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    cov[F.B s,F.B t;F.μ] = fractionalCov H s t := by
  rw [covariance_eq_sub (F.gaussian.hasGaussianLaw_eval _).memLp_two
    (F.gaussian.hasGaussianLaw_eval _).memLp_two,F.centered,zero_mul,sub_zero]
  exact F.second s t hs ht

theorem process_tests (F : FBM.{v} H)
    (hm : ∀ t, Measurable (X t)) (hg : IsGaussianProcess X P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hz : ∀ t, ∫ ω, X t ω ∂P = 0)
    (hr : ∀ s t, cov[X s,X t;P] = fractionalCov H s t)
    (S : Set ℝ) (hS : ∀ t ∈ S, 0 ≤ t) (b : ℝ → ℝ) :
    P.real {ω | ∀ t ∈ S, X t.toNNReal ω ≤ b t} =
      F.μ.real {ω | ∀ t ∈ S, F.B t ω ≤ b t} := by
  obtain ⟨U,hu,hc',h⟩ := countable_tests S b
  let _ := hc'.to_subtype
  have ht (i : U) : 0 ≤ (i : ℝ) := hS i (hu i.property)
  have he (i j : U) :
      cov[X (i:ℝ).toNNReal,X (j:ℝ).toNNReal;P] = cov[F.B i,F.B j;F.μ] := by
    rw [hr,Real.coe_toNNReal _ (ht i),Real.coe_toNNReal _ (ht j),fbm_cov F _ _ (ht i) (ht j)]
  have heq := countable_barrier_eq
    (hg.comp_right fun i : U ↦ (i:ℝ).toNNReal)
    (F.gaussian.comp_right fun i : U ↦ (i:ℝ))
    (fun _ ↦ hm _) (fun _ ↦ F.measurable _) (fun _ ↦ hz _) (fun _ ↦ F.centered _)
    he (fun i ↦ b (i:ℝ))
  unfold Measure.real
  apply congrArg ENNReal.toReal
  refine Eq.trans ?_ (heq.trans ?_)
  · apply measure_congr
    filter_upwards [hc] with ω hω
    exact propext ((h _ (hω.comp continuous_real_toNNReal)).trans (by simp))
  apply congrArg F.μ
  ext ω
  exact ((h _ (F.paths ω)).trans (by simp)).symm

theorem continuous_realization (F : FBM.{v} H)
    (hm : ∀ t, Measurable (X t)) (hg : IsGaussianProcess X P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hz : ∀ t, ∫ ω, X t ω ∂P = 0)
    (hr : ∀ s t, cov[X s,X t;P] = fractionalCov H s t)
    (b : ℝ → ℝ) (T : ℝ) :
    P.real {ω | ∀ t : ℝ≥0, 1 ≤ (t:ℝ) → (t:ℝ) ≤ T → X t ω ≤ b t} =
      continuousProb F b T := by
  refine Eq.trans ?_ (process_tests F hm hg hc hz hr (Icc 1 T)
    (fun _ ht ↦ zero_le_one.trans ht.1) b)
  apply congrArg P.real
  ext ω
  constructor
  · intro h t ht
    have hu : (t.toNNReal : ℝ) = t := Real.coe_toNNReal _ (zero_le_one.trans ht.1)
    simpa only [hu] using h t.toNNReal (ht.1.trans_eq hu.symm) (hu.trans_le ht.2)
  intro h t ht ht'
  simpa only [Real.toNNReal_coe] using h t ⟨ht,ht'⟩

theorem integer_realization (F : FBM.{v} H)
    (hm : ∀ t, Measurable (X t)) (hg : IsGaussianProcess X P)
    (hz : ∀ t, ∫ ω, X t ω ∂P = 0)
    (hr : ∀ s t, cov[X s,X t;P] = fractionalCov H s t)
    (b : ℕ → ℝ) (T : ℝ) :
    P.real {ω | ∀ n : ℕ, 0 < n → (n:ℝ) ≤ T → X n ω ≤ b n} =
      integerProb F b T := by
  let U := {n : ℕ | 0 < n ∧ (n:ℝ) ≤ T}
  have he (i j : U) :
      cov[X (i.val:ℝ≥0),X (j.val:ℝ≥0);P] = cov[F.B i.val,F.B j.val;F.μ] := by
    rw [hr,fbm_cov F _ _ (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    simp
  have heq := countable_barrier_eq
    (hg.comp_right fun i : U ↦ (i.val:ℝ≥0))
    (F.gaussian.comp_right fun i : U ↦ (i.val:ℝ))
    (fun _ ↦ hm _) (fun _ ↦ F.measurable _) (fun _ ↦ hz _) (fun _ ↦ F.centered _)
    he (fun i ↦ b i.val)
  unfold integerProb Measure.real
  simpa only [U,Function.comp_apply,Subtype.forall,mem_ofPred_eq,and_imp] using congrArg ENNReal.toReal heq

theorem same_continuousProb (F : FBM.{u} H) (G : FBM.{v} H) (b : ℝ → ℝ) (T : ℝ) :
    continuousProb F b T = continuousProb G b T := by
  have eq := process_tests G (X := fun t : ℝ≥0 ↦ F.B t)
    (fun _ ↦ F.measurable _) (F.gaussian.comp_right (fun t : ℝ≥0 ↦ (t:ℝ)))
    (ae_of_all _ fun ω ↦ (F.paths ω).comp NNReal.continuous_coe)
    (fun _ ↦ F.centered _) (fun s t ↦ fbm_cov F _ _ s.2 t.2)
    (Icc 1 T) (fun _ ht ↦ zero_le_one.trans ht.1) b
  refine Eq.trans ?_ eq
  apply congrArg F.μ.real
  ext ω
  exact forall_congr' fun t ↦ forall_congr' fun ht ↦ by
    rw [Real.coe_toNNReal _ (zero_le_one.trans ht.1)]

theorem same_integerProb (F : FBM.{u} H) (G : FBM.{v} H) (b : ℕ → ℝ) (T : ℝ) :
    integerProb F b T = integerProb G b T := by
  have eq := integer_realization G (X := fun t : ℝ≥0 ↦ F.B t)
    (fun _ ↦ F.measurable _) (F.gaussian.comp_right (fun t : ℝ≥0 ↦ (t:ℝ)))
    (fun _ ↦ F.centered _) (fun s t ↦ fbm_cov F _ _ s.2 t.2) b T
  simpa only [integerProb,NNReal.coe_natCast] using eq

#print axioms process_tests
#print axioms continuous_realization
#print axioms integer_realization
#print axioms same_continuousProb
#print axioms same_integerProb
end
end KiwiLean.P4a.Moving
