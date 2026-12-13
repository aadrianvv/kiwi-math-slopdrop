import KiwiLean.P5d.HighBudget
import KiwiLean.P5d.HighMoment

/-! Probability and moment bounds for the part of the argument where
a whole run itself would not fit in the shorter moment comparison. -/
namespace KiwiLean.P5d.High
open MeasureTheory ProbabilityTheory Finset
noncomputable section

variable {d n p M L A B : ℕ} {R β a ε : ℝ} {Ω : Type} [MeasurableSpace Ω]
    {X : Ω → ℕ → VectorD d} {μ : Measure Ω}

theorem abnormal_measurable (B L M : ℕ) (R : ℝ) :
    MeasurableSet (abnormal (d := d) B L M R) := by
  apply MeasurableSet.union
  · apply MeasurableSet.compl
    exact MeasurableSet.iInter (fun i ↦ MeasurableSet.iInter (fun _ ↦
      (excursion_local M R).measurable.preimage (shift_measurable (i*M))))
  · exact MeasurableSet.iUnion (fun g ↦ MeasurableSet.iUnion (fun _ ↦ gaps_measurable M R g))

theorem irregular_union (h : WalkIID X μ)
    (he : μ.real (X ⁻¹' (excursionOK M R)ᶜ) ≤ ε) (B : ℕ) :
    μ.real (X ⁻¹' (regularEvent B M R)ᶜ) ≤ (B:ℝ)*ε := by
  let _ : IsProbabilityMeasure μ := h.independent.isProbabilityMeasure
  let F (i : ℕ) := (shiftWord (i*M) ∘ X) ⁻¹' (excursionOK M R)ᶜ
  have hh (i : ℕ) : μ.real (F i) = μ.real (X ⁻¹' (excursionOK M R)ᶜ) :=
    congrArg ENNReal.toReal ((shift_law h (i*M)).measure_mem_eq
      (excursion_local M R).measurable.compl)
  have he' : X ⁻¹' (regularEvent B M R)ᶜ = ⋃ i ∈ range B, F i := by
    ext ω
    simp [F,regularEvent]
  rw [he']
  exact (measureReal_biUnion_finset_le _ _).trans
    (sum_budget _ (card_range _).le (measureReal_nonneg.trans he)
      (fun i _ ↦ (hh i).trans_le he))

theorem abnormal_mass (h : WalkIID X μ)
    (he : μ.real (X ⁻¹' (excursionOK M R)ᶜ) ≤ ε) (hβ : 0 ≤ β)
    (hg : ∀ g ∈ groups B L d, μ.real (X ⁻¹' gaps M R g) ≤ β^d) :
    μ.real (X ⁻¹' abnormal B L M R) ≤ B*ε + ((B:ℝ)^2*β)^d := by
  let _ : IsProbabilityMeasure μ := h.independent.isProbabilityMeasure
  have hh := irregular_union h he B
  rw [abnormal,Set.preimage_union,Set.preimage_iUnion]
  refine (measureReal_union_le _ _).trans (add_le_add hh ?_)
  simp only [Set.preimage_iUnion]
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  refine (sum_budget _ (groups_card B L d) (show 0 ≤ β^d by positivity) hg).trans_eq ?_
  rw [Nat.cast_pow,Nat.cast_pow,mul_pow]

variable [IsProbabilityMeasure μ]

theorem weak_positive (h : Measurable X) (hn : 0 < n) :
    1 ≤ wordMean weakLis X μ n :=
  (weak_wordScore d).mean_pos h (fun x ↦
    (strict_nonempty hn x).trans_le (strict_le_weak _ _))

theorem abnormal_cost (h : WalkIID X μ) (hp : 0 < p) (hM : 0 < M) (hB : 0 < B)
    (hA : 0 < A) (ha : 0 ≤ a)
    (hs : μ.real (X ⁻¹' abnormal B L M R) ≤ a^2)
    (hc : 7*a*(24*(p:ℝ)*B)^p ≤ B)
    (hj : (wordMean weakLis X μ (A*M))^p ≤ moment X μ p (A*M)) :
    (∫ ω, (X ⁻¹' abnormal B L M R).indicator
      (fun w ↦ (weakLis (B*M) (X w):ℝ)^p) ω ∂μ) ≤
        (B:ℝ)*moment X μ p (A*M) := by
  let s := wordMean weakLis X μ
  have h₁ : 1 ≤ s (B*M) := weak_positive h.measurable (Nat.mul_pos hB hM)
  have h₂ : 1 ≤ s (A*M) := weak_positive h.measurable (Nat.mul_pos hA hM)
  have h₃ : s (B*M) ≤ (B:ℝ)*s (A*M) :=
    ((weak_wordScore d).mean_mul h.word B M).trans
      (mul_le_mul_of_nonneg_left ((weak_wordScore d).mean_mono h.measurable
        (Nat.le_mul_of_pos_left _ hA)) (Nat.cast_nonneg _))
  have hi := rare_moment (h.weak_geometric (B*M)) (tailWidth_pos _)
    (fun ω ↦ (weak_wordScore d).bound (B*M) (X ω))
    (fun j ↦ ((weak_wordScore d).measurable _ j).preimage h.measurable) hp
    ((abnormal_measurable _ _ _ _).preimage h.measurable) ha hs
  have h₄ : 8*(p:ℝ)*(tailWidth (s (B*M)):ℝ) ≤ 24*(p:ℝ)*B*s (A*M) := by
    have hh := (tailWidth_bound h₁).trans (mul_le_mul_of_nonneg_left h₃
      (by norm_num : (0:ℝ) ≤ 3))
    exact (mul_le_mul_of_nonneg_left hh (show 0 ≤ 8*(p:ℝ) by positivity)).trans_eq (by ring)
  refine hi.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₄ p)
    (show 0 ≤ 7*a by positivity)).trans ?_)
  rw [mul_pow (24*(p:ℝ)*B),← mul_assoc (7*a)]
  exact mul_le_mul hc hj (pow_nonneg (zero_le_one.trans h₂) _) (Nat.cast_nonneg _)

#print axioms abnormal_cost
end
end KiwiLean.P5d.High
