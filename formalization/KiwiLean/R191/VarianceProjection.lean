module

public import KiwiLean.R191.PoissonLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# R191: first-order projection on an iid sample

For each coordinate i, the conditional mean of a symmetric statistic
given that coordinate is the same function of its value. Its covariance
with the statistic is its variance. Subtract the sum of all these
one-coordinate functions and use independence to obtain a lower bound,
with no nondegeneracy or differentiability requirement on the statistic.
-/

@[expose] public section

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Finset

noncomputable section

namespace KiwiLean.R191

variable {α : Type*} [MeasurableSpace α] {F : Set α → ℝ} {n : ℕ}

omit [MeasurableSpace α] in
private theorem range_insertNth (j : Fin (n+1)) (x : α) (u : Fin n → α) :
    Set.range (j.insertNth (α := fun _ => α) x u) = insert x (Set.range u) := by
  ext y
  constructor
  · rintro ⟨i,rfl⟩
    cases i using j.succAboveCases <;> simp
  · rintro (rfl | ⟨i,rfl⟩)
    · exact ⟨j, by simp⟩
    · exact ⟨j.succAbove i, by simp⟩

private theorem Regular.meas_add (h : Regular F (n+1)) :
    Measurable (fun z : α × (Fin n → α) => F (insert z.1 (Set.range z.2))) := by
  have hm := h.meas.comp (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => α)
    (0 : Fin (n+1))).symm.measurable
  simpa only [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,
    Equiv.coe_fn_mk,Function.comp_def,sample,range_insertNth] using hm

variable (μ : Measure α) [IsProbabilityMeasure μ]

/-- Expected statistic after inserting a fixed point into the old sample. -/
def insertMean (F : Set α → ℝ) (n : ℕ) (x : α) :=
  ∫ u, F (insert x (Set.range u)) ∂iid μ n

/-- Mean add-one change at the fixed point. -/
def meanGain (F : Set α → ℝ) (n : ℕ) (x : α) :=
  ∫ u, gain F n (x,u) ∂iid μ n

theorem Regular.insertMean_memLp (h : Regular F (n+1)) : MemLp (insertMean μ F n) 2 μ := by
  have hm : StronglyMeasurable (insertMean μ F n) :=
    StronglyMeasurable.integral_prod_right
      (f := fun x (u : Fin n → α) => F (insert x (Set.range u))) h.meas_add.stronglyMeasurable
  obtain ⟨c,hc⟩ := h.bounded
  refine MemLp.of_bound hm.aestronglyMeasurable c (.of_forall fun x => ?_)
  have hh (u : Fin n → α) : ‖F (insert x (Set.range u))‖ ≤ c := by
    simpa only [sample,Fin.range_cons] using hc (Fin.cons x u)
  simpa only [insertMean,probReal_univ,mul_one] using
    norm_integral_le_of_norm_le_const (μ := iid μ n) (.of_forall hh)

theorem meanGain_eq_sub (h₁ : Regular F (n+1)) (h₀ : Regular F n) :
    meanGain μ F n = fun x => insertMean μ F n x - ∫ u, sample F n u ∂iid μ n := by
  funext x
  have hx : Regular (fun s => F (insert x s)) n := by
    obtain ⟨c,hc⟩ := h₁.bounded
    exact ⟨h₁.meas_add.comp measurable_prodMk_left, c,
      fun u => by simpa only [sample,Fin.range_cons] using hc (Fin.cons x u)⟩
  exact integral_sub ((hx.sample_memLp μ).integrable one_le_two)
    ((h₀.sample_memLp μ).integrable one_le_two)

theorem Regular.meanGain_memLp (h₁ : Regular F (n+1)) (h₀ : Regular F n) :
    MemLp (meanGain μ F n) 2 μ := by
  rw [meanGain_eq_sub μ h₁ h₀]
  exact (h₁.insertMean_memLp μ).sub (memLp_const _)

/-- Integration by singling out any index, not just the first one. -/
private theorem integral_coordinate (j : Fin (n+1)) (g : α → Set α → ℝ)
    (hi : Integrable (fun u : Fin (n+1) → α => g (u j) (Set.range u)) (iid μ (n+1))) :
    (∫ u, g (u j) (Set.range u) ∂iid μ (n+1)) =
      ∫ x, ∫ u, g x (insert x (Set.range u)) ∂iid μ n ∂μ := by
  have hp := (measurePreserving_piFinSuccAbove
    (α := fun _ : Fin (n+1) => α) (fun _ => μ) j).symm _
  have he := hp.integral_comp' (fun u => g (u j) (Set.range u))
  refine he.symm.trans ((integral_prod _ (hp.integrable_comp_of_integrable hi)).trans ?_)
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,
    Equiv.coe_fn_mk,Function.comp_def,Fin.insertNth_apply_same,range_insertNth]

private theorem coordinate_covariance (h₁ : Regular F (n+1)) (j : Fin (n+1)) :
    covariance (fun u : Fin (n+1) → α => insertMean μ F n (u j))
      (sample F (n+1)) (iid μ (n+1)) = variance (insertMean μ F n) μ := by
  have hM := h₁.insertMean_memLp μ
  have hF := h₁.sample_memLp μ
  have hX : MemLp (fun u : Fin (n+1) → α => insertMean μ F n (u j)) 2 (iid μ (n+1)) :=
    hM.comp_measurePreserving (measurePreserving_eval _ j)
  rw [covariance_eq_sub hX hF, variance_eq_sub hM]
  simp only [Pi.mul_apply,Pi.pow_apply,sample]
  rw [integral_coordinate μ j (fun x s => insertMean μ F n x * F s) (hX.integrable_mul hF),
    integral_coordinate μ j (fun x _ => insertMean μ F n x) (hX.integrable one_le_two),
    integral_coordinate μ j (fun _ s => F s) (hF.integrable one_le_two)]
  simp only [integral_const_mul,integral_const,probReal_univ,one_smul,sq,insertMean]

/-- The order-one Hoeffding projection inequality, on the actual iid law. -/
theorem variance_lower_projection (h₁ : Regular F (n+1)) (h₀ : Regular F n) :
    ((n:ℝ)+1) * variance (meanGain μ F n) μ ≤
      variance (sample F (n+1)) (iid μ (n+1)) := by
  have hm := h₁.insertMean_memLp μ
  rw [meanGain_eq_sub μ h₁ h₀,variance_sub_const hm.aestronglyMeasurable]
  let X (j : Fin (n+1)) (u : Fin (n+1) → α) := insertMean μ F n (u j)
  have hX (j : Fin (n+1)) : MemLp (X j) 2 (iid μ (n+1)) :=
    hm.comp_measurePreserving (measurePreserving_eval _ j)
  have hs : MemLp (∑ j, X j) 2 (iid μ (n+1)) := by
    simpa only [← Finset.sum_apply] using memLp_finsetSum univ (fun j _ => hX j)
  have hv : variance (∑ j, X j) (iid μ (n+1)) =
      ∑ _j : Fin (n+1), variance (insertMean μ F n) μ :=
    variance_sum_pi (Ω := fun _ : Fin (n+1) => α) (μ := fun _ => μ)
      (X := fun _ => insertMean μ F n) (fun _ => hm)
  have hn := variance_nonneg ((∑ j, X j) - sample F (n+1)) (iid μ (n+1))
  rw [variance_sub hs (h₁.sample_memLp μ),hv,covariance_sum_left hX (h₁.sample_memLp μ)] at hn
  simp only [X,coordinate_covariance μ h₁,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_succ] at hn
  linarith

private theorem variance_lower_on_set {f : α → ℝ} (hf : MemLp f 2 μ) {A : Set α}
    (hA : MeasurableSet A) {c : ℝ} (hc : ∀ x ∈ A, c^2 ≤ (f x - ∫ y, f y ∂μ)^2) :
    μ.real A * c^2 ≤ variance f μ := by
  have hi : Integrable (fun x => (f x - ∫ y, f y ∂μ)^2) μ :=
    (hf.sub (memLp_const _)).integrable_sq
  rw [variance_eq_integral hf.aestronglyMeasurable.aemeasurable,← smul_eq_mul,
    ← integral_indicator_const _ hA]
  refine integral_mono ((integrable_const _).indicator hA) hi (fun x => ?_)
  by_cases hx : x ∈ A
  · rw [Set.indicator_of_mem hx]
    exact hc x hx
  · rw [Set.indicator_of_notMem hx]
    exact sq_nonneg _

/-- Two sets with a gap in their conditional means suffice. Compare the
overall mean to the midpoint, so at least one set is far from the mean. -/
theorem variance_lower_separated {f : α → ℝ} (hf : MemLp f 2 μ)
    {A B : Set α} (hA : MeasurableSet A) (hB : MeasurableSet B)
    {a b : ℝ} (hba : b ≤ a) (ha : ∀ x ∈ A, a ≤ f x) (hb : ∀ x ∈ B, f x ≤ b) :
    μ.real A * μ.real B * ((a-b)/2)^2 ≤ variance f μ := by
  have hpos : 0 ≤ (a-b)/2 := by linarith
  rcases le_total (∫ y, f y ∂μ) ((a+b)/2) with h | h
  · refine (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right measureReal_nonneg measureReal_le_one) (sq_nonneg _)).trans
      (variance_lower_on_set μ hf hA ?_)
    exact fun x hx => pow_le_pow_left₀ hpos (by linarith [ha x hx]) _
  · refine (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left measureReal_nonneg measureReal_le_one) (sq_nonneg _)).trans
      (variance_lower_on_set μ hf hB ?_)
    intro x hx
    rw [← neg_sq (f x - _)]
    exact pow_le_pow_left₀ hpos (by linarith [hb x hx]) _

/-- A ready-to-use projection estimate in terms of expected gains. -/
theorem variance_lower_of_gaps (h₁ : Regular F (n+1)) (h₀ : Regular F n)
    {A B : Set α} (hA : MeasurableSet A) (hB : MeasurableSet B)
    {a b : ℝ} (hba : b ≤ a)
    (ha : ∀ x ∈ A, a ≤ meanGain μ F n x) (hb : ∀ x ∈ B, meanGain μ F n x ≤ b) :
    ((n:ℝ)+1) * (μ.real A * μ.real B * ((a-b)/2)^2) ≤
      variance (sample F (n+1)) (iid μ (n+1)) :=
  (mul_le_mul_of_nonneg_left
    (variance_lower_separated μ (h₁.meanGain_memLp μ h₀) hA hB hba ha hb)
    (by positivity)).trans (variance_lower_projection μ h₁ h₀)

end KiwiLean.R191
