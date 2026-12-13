import KiwiLean.P5d.SmoothTaylor

/-! Extract reusable moment and tail budgets from the original law.
All vector norms are the ordinary coordinate sup norm. -/
namespace KiwiLean.P5d.Smooth
open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
  {X : Ω → ℕ → VectorD d} {μ : ProbabilityMeasure (VectorD d)} {c : ℝ}

structure Moments (μ : ProbabilityMeasure (VectorD d)) (S : Matrix (Fin d) (Fin d) ℝ) : Prop where
  first : ∀ i, Integrable (fun x ↦ x i) (μ : Measure (VectorD d))
  second : ∀ i j, Integrable (fun x ↦ x i*x j) (μ : Measure (VectorD d))
  mean : ∀ i, (∫ x, x i ∂(μ : Measure (VectorD d))) = 0
  cov : ∀ i j, (∫ x, x i*x j ∂(μ : Measure (VectorD d))) = S i j

theorem moments_of_iid (h : WalkIID X (P : Measure Ω))
    (hμ : (P : Measure Ω).map (fun ω ↦ X ω 0) = (μ : Measure (VectorD d)))
    (hs : stepCovariance X (P : Measure Ω) = S) : Moments μ S := by
  have hm : AEMeasurable (fun ω ↦ X ω 0) (P : Measure Ω) :=
    ((measurable_pi_apply 0).comp h.measurable).aemeasurable
  constructor
  · intro i
    rw [← hμ,integrable_map_measure (by apply Measurable.aestronglyMeasurable; fun_prop) hm]
    exact (h.finite i).integrable (by norm_num)
  · intro i j
    rw [← hμ,integrable_map_measure (by apply Measurable.aestronglyMeasurable; fun_prop) hm]
    exact (h.finite i).integrable_mul (h.finite j)
  · intro i
    rw [← hμ,integral_map hm (by apply Measurable.aestronglyMeasurable; fun_prop)]
    exact h.centered i
  · intro i j
    rw [← hμ,integral_map hm (by apply Measurable.aestronglyMeasurable; fun_prop),← hs]
    simp only [stepCovariance,Matrix.of_apply,covariance,h.centered,sub_zero]

theorem gaussian_moments (hs : S.PosDef) : Moments (stepLaw S) S :=
  moments_of_iid (stream_iid S) (step_law S 0).map_eq (stream_covariance hs.posSemidef)

private theorem norm_exp_sum (hd : 0 < d) (hc : 0 ≤ c) (x : VectorD d) :
    exp (c*‖x‖) ≤ ∑ i, (exp (c*x i) + exp (-(c*x i))) := by
  obtain ⟨i,hi,hm⟩ := exists_max_image (univ : Finset (Fin d)) (fun j ↦ ‖x j‖)
    ⟨⟨0,hd⟩,mem_univ _⟩
  have he : ‖x‖ = |x i| := by
    rw [← Real.norm_eq_abs]
    exact le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      (fun j ↦ hm j (mem_univ _))) (norm_le_pi_norm x i)
  refine le_trans (b := exp (c*x i)+exp (-(c*x i))) ?_
    (single_le_sum (f := fun j ↦ exp (c*x j)+exp (-(c*x j)))
      (fun _ _ ↦ by positivity) hi)
  rw [he,show c*|x i| = |c*x i| by rw [abs_mul,abs_of_nonneg hc]]
  by_cases hp : 0 ≤ c*x i
  · rw [abs_of_nonneg hp]
    exact le_add_of_nonneg_right (exp_pos _).le
  · rw [abs_of_neg (lt_of_not_ge hp)]
    exact le_add_of_nonneg_left (exp_pos _).le

theorem norm_exp_integrable (hd : 0 < d) (hc : 0 ≤ c)
    (hi : ∀ i : Fin d, Integrable (fun x ↦ exp (c*x i)) (μ : Measure (VectorD d)) ∧
      Integrable (fun x ↦ exp (-(c*x i))) (μ : Measure (VectorD d))) :
    Integrable (fun x ↦ exp (c*‖x‖)) (μ : Measure (VectorD d)) := by
  apply (integrable_finsetSum univ (fun i _ ↦ (hi i).1.add (hi i).2)).mono' (by fun_prop)
  refine Eventually.of_forall fun x ↦ ?_
  rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  exact norm_exp_sum hd hc x

theorem norm_exp_of_local (h : WalkIID X (P : Measure Ω)) (hd : 0 < d)
    (hμ : (P : Measure Ω).map (fun ω ↦ X ω 0) = (μ : Measure (VectorD d)))
    (hlocal : ∃ r : ℝ, 0 < r ∧ ∀ L : VectorD d →L[ℝ] ℝ, ‖L‖ < r →
      Integrable (fun ω ↦ exp (L (X ω 0))) (P : Measure Ω)) :
    ∃ c : ℝ, 0 < c ∧ Integrable (fun x ↦ exp (2*c*‖x‖)) (μ : Measure (VectorD d)) := by
  obtain ⟨r,hr,hf⟩ := hlocal
  let c := r/4
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c,hc,norm_exp_integrable hd (by positivity) ?_⟩
  intro i
  let L : VectorD d →L[ℝ] ℝ := (2*c) • ContinuousLinearMap.proj i
  have hl : ‖L‖ < r := by
    refine lt_of_le_of_lt (b := 2*c) (L.opNorm_le_bound (by positivity) ?_) ?_
    · intro x
      change ‖2*c*x i‖ ≤ _
      rw [norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ 2*c)]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x i) (by positivity)
    · unfold c; linarith only [hr]
  have hm : AEMeasurable (fun ω ↦ X ω 0) (P : Measure Ω) :=
    ((measurable_pi_apply 0).comp h.measurable).aemeasurable
  constructor <;> rw [← hμ,integrable_map_measure (by apply Measurable.aestronglyMeasurable; fun_prop) hm]
  · exact hf L hl
  · exact hf (-L) (by rw [norm_neg]; exact hl)

theorem norm_exp_gaussian (hd : 0 < d) (S : Matrix (Fin d) (Fin d) ℝ)
    (hc : 0 ≤ c) :
    Integrable (fun x ↦ exp (c*‖x‖)) (stepLaw S : Measure (VectorD d)) := by
  refine norm_exp_integrable hd hc fun i ↦ ?_
  let L : VectorD d →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have ht (t : ℝ) : Integrable (fun x ↦ exp (t*x i)) (stepLaw S : Measure (VectorD d)) := by
    have hg := step_matching S L
    change Integrable (fun x ↦ exp (t*L (id x))) _
    rw [← mgf_pos_iff,mgf_gaussianReal hg]
    exact exp_pos _
  exact ⟨ht c,by simpa only [neg_mul] using ht (-c)⟩

theorem weight_integrable (hc : 0 < c)
    (hi : Integrable (fun x ↦ exp (2*c*‖x‖)) (μ : Measure (VectorD d))) :
    Integrable (weight c) (μ : Measure (VectorD d)) := by
  apply (hi.const_mul (1 + 2/c^2 + 6/c^3)).mono' (by unfold weight; fun_prop)
  refine Eventually.of_forall fun x ↦ ?_
  have h₁ := one_le_exp_iff.mpr (mul_nonneg hc.le (norm_nonneg x))
  have h₂ := pow_div_factorial_le_exp (c*‖x‖) (mul_nonneg hc.le (norm_nonneg x)) 2
  have h₃ := pow_div_factorial_le_exp (c*‖x‖) (mul_nonneg hc.le (norm_nonneg x)) 3
  norm_num [Nat.factorial,mul_pow] at h₂ h₃
  have h₂' : ‖x‖^2 ≤ 2/c^2 * exp (c*‖x‖) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith only [h₂]
  have h₃' : ‖x‖^3 ≤ 6/c^3 * exp (c*‖x‖) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith only [h₃]
  unfold weight
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),show 2*c*‖x‖ = c*‖x‖+c*‖x‖ by ring,
    exp_add,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith only [h₁,h₂',h₃']) (exp_pos _).le

theorem matched_budget (hd : 0 < d) (S : Matrix (Fin d) (Fin d) ℝ) (hc : 0 < c)
    (hi : Integrable (fun x ↦ exp (2*c*‖x‖)) (μ : Measure (VectorD d))) :
    ∃ M : ℝ, 1 ≤ M ∧ Budget μ c M ∧ Budget (stepLaw S) c M := by
  let u := ∫ x, weight c x ∂(μ : Measure (VectorD d))
  let v := ∫ x, weight c x ∂(stepLaw S : Measure (VectorD d))
  exact ⟨max 1 (max u v),le_max_left _ _,
    ⟨hc,weight_integrable hc hi,(le_max_left u v).trans (le_max_right _ _)⟩,
    ⟨hc,weight_integrable hc (norm_exp_gaussian hd S (by positivity)),
      (le_max_right u v).trans (le_max_right _ _)⟩⟩

#print axioms moments_of_iid
#print axioms gaussian_moments
#print axioms norm_exp_of_local
#print axioms matched_budget
end
end KiwiLean.P5d.Smooth