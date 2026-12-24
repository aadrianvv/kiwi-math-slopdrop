module

public import KiwiLean.R191.EfronStein
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# R191 §4: conditioning on the defining points

There are three independent blocks: all `d` points of the first facet,
the `q=d-l` fresh points of the second, and `m=n-d-q` remaining points.
A fixed permutation puts the blocks in their sample positions. We only
need a cap for each nonempty section; no measurable choice of cap is made.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace KiwiLean.R191

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
variable {d q m n : ℕ}

/-- The event that no draw is in the open exterior cap `C`. -/
def avoids (m : ℕ) (C : Set α) : Set (Fin m → α) := Set.univ.pi (fun _ => Cᶜ)

theorem prob_avoids (μ : Measure α) [IsProbabilityMeasure μ]
    {C : Set α} (hC : MeasurableSet C) (m : ℕ) :
    (iid μ m).real (avoids m C) = (1 - μ.real C)^m := by
  rw [← probReal_univ (μ := μ), ← measureReal_compl hC]
  simp only [iid, avoids, Measure.real_def, Measure.pi_pi, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow]

/-- Joint estimate for the exceptional first shell `nt ≤ 1` and all larger
shells. The assumption `n ≤ 2m` holds for all overlaps when `4d ≤ n`. -/
theorem prob_avoids_le (μ : Measure α) [IsProbabilityMeasure μ]
    {C : Set α} (hC : MeasurableSet C) {t : ℝ} (ht : 0 ≤ t)
    (hm : n ≤ 2*m) (hc : n*t ≤ 1 ∨ t/2 ≤ μ.real C) :
    (iid μ m).real (avoids m C) ≤ Real.exp (1/4) * Real.exp (-(n*t/4)) := by
  rw [← Real.exp_add]
  rcases hc with h | h
  · exact measureReal_le_one.trans (Real.one_le_exp_iff.mpr (by linarith))
  rw [prob_avoids μ hC]
  have h₀ : 0 ≤ 1 - μ.real C := sub_nonneg.mpr measureReal_le_one
  have he : 1 - μ.real C ≤ Real.exp (-μ.real C) := by
    simpa only [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-μ.real C)
  refine (pow_le_pow_left₀ h₀ he m).trans ?_
  rw [← Real.exp_nat_mul, Real.exp_le_exp]
  have h' : (n:ℝ) ≤ 2*m := by exact_mod_cast hm
  linarith [mul_le_mul_of_nonneg_right h' ht,
    mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) m)]

/-- Integrate a pointwise upper bound on the real masses of the fibres. -/
theorem prod_section_le (μ : Measure α) (ν : Measure β)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {s : Set (α × β)} (hs : MeasurableSet s)
    {f : α → ℝ} (hf : Integrable f μ)
    (h : ∀ᵐ x ∂μ, ν.real (Prod.mk x ⁻¹' s) ≤ f x) :
    (μ.prod ν).real s ≤ ∫ x, f x ∂μ := by
  have hi : Integrable (s.indicator (1 : α × β → ℝ)) (μ.prod ν) :=
    (integrable_const (1:ℝ)).indicator hs
  rw [← integral_indicator_one hs, integral_prod _ hi]
  refine integral_mono_ae hi.integral_prod_left hf ?_
  filter_upwards [h] with x hx
  rw [← integral_indicator_one (measurable_prodMk_left hs)] at hx
  exact hx

/-- Only the outer measure of the admissible defining tuples is needed.
In particular we do not need a measurable choice of witness caps. -/
theorem prod_section_supported_le (μ : Measure α) (ν : Measure β)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {s : Set (α × β)} (hs : MeasurableSet s)
    (T : Set α) {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ᵐ x ∂μ, (∃ y, (x,y) ∈ s) → x ∈ T ∧ ν.real (Prod.mk x ⁻¹' s) ≤ A) :
    (μ.prod ν).real s ≤ A * μ.real T := by
  have hm := measurableSet_toMeasurable μ T
  have hi := (integrable_const (μ := μ) A).indicator hm
  refine (prod_section_le μ ν hs hi ?_).trans_eq ?_
  · filter_upwards [h] with x hx
    by_cases e : ∃ y, (x,y) ∈ s
    · obtain ⟨ht,hle⟩ := hx e
      rw [Set.indicator_of_mem (subset_toMeasurable μ T ht)]
      exact hle
    · have he : Prod.mk x ⁻¹' s = ∅ := by
        exact Set.eq_empty_of_forall_notMem fun y hy => e ⟨y,hy⟩
      rw [he, measureReal_empty]
      exact Set.indicator_nonneg (fun _ _ => hA) _
  · rw [integral_indicator_const A hm, smul_eq_mul, Measure.real_def, measure_toMeasurable]
    exact mul_comm _ _

/-- Permute the two blocks of defining points and the remaining draws into
their original positions. -/
def joinBlocks (e : ((Fin d ⊕ Fin q) ⊕ Fin m) ≃ Fin n)
    (z : ((Fin d → α) × (Fin q → α)) × (Fin m → α)) : Fin n → α :=
  fun i => Sum.elim (Sum.elim z.1.1 z.1.2) z.2 (e.symm i)

theorem joinBlocks_preserving (μ : Measure α) [IsProbabilityMeasure μ]
    (e : ((Fin d ⊕ Fin q) ⊕ Fin m) ≃ Fin n) :
    MeasurePreserving (joinBlocks e)
      (((iid μ d).prod (iid μ q)).prod (iid μ m)) (iid μ n) := by
  have h₁ := measurePreserving_sumPiEquivProdPi_symm
    (X := fun _ : Fin d ⊕ Fin q => α) (fun _ => μ)
  have h₂ := measurePreserving_sumPiEquivProdPi_symm
    (X := fun _ : (Fin d ⊕ Fin q) ⊕ Fin m => α) (fun _ => μ)
  have h₃ := measurePreserving_arrowCongr' (fun _ => μ) (fun _ => μ)
    e (MeasurableEquiv.refl α) (fun _ => MeasurePreserving.id μ)
  exact h₃.comp (h₂.comp (h₁.prod (MeasurePreserving.id (iid μ m))))

/-- For each fixed fresh point and each pair of defining blocks: if the
pair can occur, the two tuple tests pass and the remaining draws must avoid
one common measurable set. The witness may depend on the defining points
but *not* on the remaining sample. -/
def PairWitness (μ : Measure α) (t : ℝ)
    (e : ((Fin d ⊕ Fin q) ⊕ Fin m) ≃ Fin n)
    (T : α → Set (Fin d → α)) (U : α → Set (Fin q → α))
    (s : Set (α × (Fin n → α))) : Prop :=
  ∀ᵐ x ∂μ, ∀ᵐ p ∂(iid μ d).prod (iid μ q),
    (∃ r, (x, joinBlocks e (p,r)) ∈ s) →
      p.1 ∈ T x ∧ p.2 ∈ U x ∧
      ∃ C : Set α, MeasurableSet C ∧ (n*t ≤ 1 ∨ t/2 ≤ μ.real C) ∧
        ∀ r, (x, joinBlocks e (p,r)) ∈ s → r ∈ avoids m C

/-- The probability of a pair of facets is bounded by the empty-cap factor
times the integrated product of the two tuple tests. A measurable integrable
majorant `f` suffices in place of that product. -/
theorem pair_probability_le (μ : Measure α) [IsProbabilityMeasure μ]
    {t : ℝ} (ht : 0 ≤ t) (hm : n ≤ 2*m)
    {e : ((Fin d ⊕ Fin q) ⊕ Fin m) ≃ Fin n}
    {T : α → Set (Fin d → α)} {U : α → Set (Fin q → α)}
    {s : Set (α × (Fin n → α))} (hs : MeasurableSet s)
    (hw : PairWitness μ t e T U s) {f : α → ℝ} (hf : Integrable f μ)
    (hb : ∀ᵐ x ∂μ, (iid μ d).real (T x) * (iid μ q).real (U x) ≤ f x) :
    (μ.prod (iid μ n)).real s ≤
      Real.exp (1/4) * Real.exp (-(n*t/4)) * ∫ x, f x ∂μ := by
  let a := Real.exp (1/4) * Real.exp (-(n*t/4))
  have ha : 0 ≤ a := by unfold a; positivity
  rw [← integral_const_mul]
  refine prod_section_le μ _ hs (hf.const_mul a) ?_
  filter_upwards [hw, hb] with x hx hbx
  let s' := joinBlocks e ⁻¹' (Prod.mk x ⁻¹' s)
  have hp := joinBlocks_preserving μ e
  have hm' : MeasurableSet (Prod.mk x ⁻¹' s) := measurable_prodMk_left hs
  have hs' : MeasurableSet s' := hp.measurable hm'
  rw [Measure.real_def, ← hp.measure_preimage hm'.nullMeasurableSet]
  have htup : ((iid μ d).prod (iid μ q)).real (T x ×ˢ U x) ≤ f x := by
    simpa only [Measure.real_def, Measure.prod_prod, ENNReal.toReal_mul] using hbx
  refine (prod_section_supported_le _ _ hs' (T x ×ˢ U x) ha ?_).trans
    (mul_le_mul_of_nonneg_left htup ha)
  filter_upwards [hx] with p hp'
  intro hne
  obtain ⟨ht₁, ht₂, C, hC, hc, hr⟩ := hp' hne
  exact ⟨⟨ht₁, ht₂⟩, (measureReal_mono (show Prod.mk p ⁻¹' s' ⊆ avoids m C from
    fun r h => hr r h)).trans (prob_avoids_le μ hC ht hm hc)⟩

end KiwiLean.R191
