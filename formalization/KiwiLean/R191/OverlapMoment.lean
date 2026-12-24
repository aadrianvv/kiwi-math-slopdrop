import KiwiLean.R191.CapAvoidance
import KiwiLean.R191.FaceCounting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# R191 §4: visible facet second moments

The shell count is a sum of event indicators over d-subsets of the sample.
The square expansion is an exact ordered-pair partition by overlap size.
Nonidentical pairs use two disjoint tuple tests, whereas the diagonal uses
only the first test. The only probabilistic input is the iid product law;
the cap and incidence hypotheses are separated from the probability bound.
-/

open MeasureTheory Finset

noncomputable section

namespace KiwiLean.R191

variable {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
variable {d n q : ℕ}

/-- The second tuple test imposes no condition for an identical pair. -/
def freshTest (T : (k : ℕ) → α → Set (Fin k → α)) (q : ℕ) (x : α) : Set (Fin q → α) :=
  if q = 0 then Set.univ else T q x

/-- The ingredients (6) and (7), with the two potentially different constants
displayed. No joint measurable choice of cap is required. -/
structure TupleEstimates (μ : Measure α) (d : ℕ) (t w C B : ℝ)
    (T : (k : ℕ) → α → Set (Fin k → α)) (V : α → ℝ) : Prop where
  integrable : Integrable V μ
  integrable_sq : Integrable (fun x => V x ^ 2) μ
  first : (∫ x, V x ∂μ) ≤ B * t * w
  second : (∫ x, V x ^ 2 ∂μ) ≤ B * t^2 * w
  tuples : ∀ k, 1 ≤ k → k ≤ d → ∀ᵐ x ∂μ, (iid μ k).real (T k x) ≤ C * t^(k-1) * V x

variable {μ : Measure α} [IsProbabilityMeasure μ] {t w C B : ℝ}
  {T : (k : ℕ) → α → Set (Fin k → α)} {V : α → ℝ}

/-- Integrating the tuple tests gives the correct power `t^(d+q)` in both
the diagonal (`q=0`) and off-diagonal (`q>0`) cases. -/
theorem TupleEstimates.majorant (h : TupleEstimates μ d t w C B T V)
    (hd : 1 ≤ d) (hq : q ≤ d) (ht : 0 ≤ t) (hw : 0 ≤ w) (hc : 1 ≤ C) (hb : 0 ≤ B) :
    ∃ f : α → ℝ, Integrable f μ ∧
      (∀ᵐ x ∂μ, (iid μ d).real (T d x) * (iid μ q).real (freshTest T q x) ≤ f x) ∧
      (∫ x, f x ∂μ) ≤ C^2 * B * t^(d+q) * w := by
  have hc' : 0 ≤ C := by linarith
  by_cases hq₀ : q = 0
  · subst q
    refine ⟨fun x => C * t^(d-1) * V x, h.integrable.const_mul _, ?_, ?_⟩
    · simpa only [freshTest, ite_true, probReal_univ, mul_one] using h.tuples d hd le_rfl
    · rw [integral_const_mul, Nat.add_zero]
      calc
        _ ≤ C * t^(d-1) * (B * t * w) :=
          mul_le_mul_of_nonneg_left h.first (by positivity)
        _ = C * B * t^d * w := by
          have he : t^(d-1) * t = t^d := by rw [← pow_succ, Nat.sub_add_cancel hd]
          rw [← he]
          ring
        _ ≤ _ := by
          have he : C ≤ C^2 := by nlinarith
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right he hb) (by positivity)) hw
  · have hq' : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr hq₀
    refine ⟨fun x => (C * t^(d-1)) * (C * t^(q-1)) * V x ^ 2,
      h.integrable_sq.const_mul _, ?_, ?_⟩
    · filter_upwards [h.tuples d hd le_rfl, h.tuples q hq' hq] with x hx hy
      simp only [freshTest, ite_eq_right hq₀]
      exact (mul_le_mul hx hy measureReal_nonneg (measureReal_nonneg.trans hx)).trans_eq (by ring)
    · rw [integral_const_mul]
      refine (mul_le_mul_of_nonneg_left h.second (by positivity :
        0 ≤ C * t^(d-1) * (C * t^(q-1)))).trans_eq ?_
      have he : t^(d-1) * t^(q-1) * t^2 = t^(d+q) := by
        rw [← pow_add, ← pow_add, show d-1+(q-1)+2 = d+q by omega]
      rw [← he]
      ring

/-- The visible-facet variable for one shell, indexed by its d-point
defining sets. -/
def shellCount (d : ℕ) (E : Finset (Fin n) → Set Ω) (z : Ω) : ℝ :=
  ∑ I ∈ (univ : Finset (Fin n)).powersetCard d, (E I).indicator (1 : Ω → ℝ) z

omit [MeasurableSpace Ω] in
theorem shellCount_nonneg (d : ℕ) (E : Finset (Fin n) → Set Ω) (z : Ω) :
    0 ≤ shellCount d E z :=
  sum_nonneg fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _

omit [MeasurableSpace Ω] in
theorem shellCount_sq (d : ℕ) (E : Finset (Fin n) → Set Ω) (z : Ω) :
    shellCount d E z ^ 2 =
      ∑ l ∈ range (d+1), ∑ p ∈ overlapPairs n d l,
        (E p.1 ∩ E p.2).indicator (1 : Ω → ℝ) z := by
  rw [sum_overlapPairs, sum_product, shellCount, sq, sum_mul_sum]
  refine sum_congr rfl fun I _ => sum_congr rfl fun J _ => ?_
  by_cases hi : z ∈ E I <;> by_cases hj : z ∈ E J <;> simp [Set.indicator, hi, hj]

variable {ν : Measure Ω} [IsFiniteMeasure ν] {E : Finset (Fin n) → Set Ω}

theorem shellCount_integrable_sq (ν : Measure Ω) [IsFiniteMeasure ν]
    (he : ∀ I, I.card = d → MeasurableSet (E I)) :
    Integrable (fun z => shellCount d E z ^ 2) ν := by
  simp only [shellCount_sq]
  refine integrable_finsetSum _ fun l _ => integrable_finsetSum _ fun p hp => ?_
  obtain ⟨hi,hj,_⟩ := mem_overlapPairs.mp hp
  exact (integrable_const (1:ℝ)).indicator ((he _ hi).inter (he _ hj))

/-- Exact expansion of the second moment into pair probabilities. -/
theorem shell_second_moment_eq (ν : Measure Ω) [IsFiniteMeasure ν]
    (he : ∀ I, I.card = d → MeasurableSet (E I)) :
    (∫ z, shellCount d E z ^ 2 ∂ν) =
      ∑ l ∈ range (d+1), ∑ p ∈ overlapPairs n d l, ν.real (E p.1 ∩ E p.2) := by
  have hi (l : ℕ) (p) (hp : p ∈ overlapPairs n d l) :
      Integrable ((E p.1 ∩ E p.2).indicator (1 : Ω → ℝ)) ν := by
    obtain ⟨ha,hb,_⟩ := mem_overlapPairs.mp hp
    exact (integrable_const (1:ℝ)).indicator ((he _ ha).inter (he _ hb))
  simp only [shellCount_sq]
  rw [integral_finsetSum _ (fun l _ => integrable_finsetSum _ (hi l))]
  refine sum_congr rfl fun l _ => ?_
  rw [integral_finsetSum _ (hi l)]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨ha,hb,_⟩ := mem_overlapPairs.mp hp
  exact integral_indicator_one ((he _ ha).inter (he _ hb))

/-- A deterministic/geometric witness for each overlap. It includes a
permutation of the sample indices and says what a contributing pair forces,
not a bound on the probability of contribution. -/
def ShellWitness (μ : Measure α) (d : ℕ) (t : ℝ) (T : (k : ℕ) → α → Set (Fin k → α))
    (E : Finset (Fin n) → Set (α × (Fin n → α))) : Prop :=
  ∀ l ∈ range (d+1), ∀ p ∈ overlapPairs n d l,
    ∃ e : ((Fin d ⊕ Fin (d-l)) ⊕ Fin (n-(2*d-l))) ≃ Fin n,
      PairWitness μ t e (T d) (freshTest T (d-l)) (E p.1 ∩ E p.2)

/-- The dimension and input-constant dependence in (8). -/
def momentFactor (d : ℕ) (C B : ℝ) :=
  ((d:ℝ)+1) * 2^d * Real.exp (1/4) * C^2 * B

theorem momentFactor_nonneg (d : ℕ) (C : ℝ) (hB : 0 ≤ B) : 0 ≤ momentFactor d C B := by
  unfold momentFactor
  positivity

/-- **R191 (8)**. Every overlap, including the diagonal, is covered. -/
theorem shell_second_moment_le (hd : 1 ≤ d) (hn : 4*d ≤ n)
    (ht : 0 ≤ t) (hw : 0 ≤ w) (hc : 1 ≤ C) (hb : 0 ≤ B)
    (h : TupleEstimates μ d t w C B T V)
    {events : Finset (Fin n) → Set (α × (Fin n → α))}
    (he : ∀ I, I.card = d → MeasurableSet (events I))
    (hwit : ShellWitness μ d t T events) :
    (∫ z, shellCount d events z ^ 2 ∂μ.prod (iid μ n)) ≤
      momentFactor d C B * (1+n*t)^(2*d) * Real.exp (-(n*t/4)) * w := by
  let R := Real.exp (1/4) * Real.exp (-(n*t/4))
  have hr : 0 ≤ R := by unfold R; positivity
  let K := (2:ℝ)^d * R * (C^2 * B) * (1+n*t)^(2*d) * w
  have hsum (l : ℕ) (hl : l ∈ range (d+1)) :
      (∑ p ∈ overlapPairs n d l, (μ.prod (iid μ n)).real (events p.1 ∩ events p.2)) ≤ K := by
    have hl' : l ≤ d := Nat.le_of_lt_succ (mem_range.mp hl)
    have hpair (p) (hp : p ∈ overlapPairs n d l) :
        (μ.prod (iid μ n)).real (events p.1 ∩ events p.2) ≤ R * (C^2 * B * t^(2*d-l) * w) := by
      obtain ⟨ha,hb',_⟩ := mem_overlapPairs.mp hp
      obtain ⟨e, hwe⟩ := hwit l hl p hp
      obtain ⟨f, hf, hbound, hint⟩ := h.majorant hd (Nat.sub_le d l) ht hw hc hb
      rw [show d+(d-l) = 2*d-l by omega] at hint
      exact (pair_probability_le μ ht (by omega : n ≤ 2*(n-(2*d-l)))
        ((he _ ha).inter (he _ hb')) hwe hf hbound).trans (mul_le_mul_of_nonneg_left hint hr)
    have hcard : ((overlapPairs n d l).card : ℝ) ≤ 2^d * (n:ℝ)^(2*d-l) := by
      exact_mod_cast card_overlapPairs_le n d l
    have hp : (n*t)^(2*d-l) ≤ (1+n*t)^(2*d) := by
      refine (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_left zero_le_one) _).trans ?_
      exact pow_le_pow_right₀ (by simpa using (show 0 ≤ n*t by positivity)) (Nat.sub_le _ _)
    calc
      _ ≤ ((overlapPairs n d l).card : ℝ) * (R * (C^2 * B * t^(2*d-l) * w)) := by
        simpa only [nsmul_eq_mul] using sum_le_card_nsmul _ _ _ hpair
      _ ≤ (2^d * (n:ℝ)^(2*d-l)) * (R * (C^2 * B * t^(2*d-l) * w)) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 2^d * R * (C^2 * B) * (n*t)^(2*d-l) * w := by rw [mul_pow]; ring
      _ ≤ K := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by positivity)) hw
  rw [shell_second_moment_eq _ he]
  refine (sum_le_card_nsmul _ _ K hsum).trans_eq ?_
  rw [nsmul_eq_mul, card_range, Nat.cast_add, Nat.cast_one]
  unfold K R momentFactor
  ring

end KiwiLean.R191
