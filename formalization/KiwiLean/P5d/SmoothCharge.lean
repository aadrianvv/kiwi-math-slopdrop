import KiwiLean.P5d.SmoothTest

/-! The symmetric price of one replacement only needs to multiply
the part of a statistic that can see the chosen coordinate. -/
namespace KiwiLean.P5d.Hybrid
open MeasureTheory Finset KiwiLean.P5d.Haar
noncomputable section

def Near (c e x y : ℝ) : Prop := x ≤ c*(y+e) ∧ y ≤ c*(x+e)

variable {c e c' e' x y z : ℝ}

theorem Near.symm (h : Near c e x y) : Near c e y x := ⟨h.2,h.1⟩

theorem Near.trans (h : Near c e x y) (h' : Near c' e' y z)
    (hc : 1 ≤ c) (hc' : 1 ≤ c') (he : 0 ≤ e) (he' : 0 ≤ e') :
    Near (c*c') (e+e') x z := by
  constructor
  · have hh := add_le_add h'.1 (le_mul_of_one_le_left he hc')
    refine h.1.trans ((mul_le_mul_of_nonneg_left hh (zero_le_one.trans hc)).trans_eq ?_)
    ring
  · have hh := add_le_add h.2 (le_mul_of_one_le_left he' hc)
    refine h'.2.trans ((mul_le_mul_of_nonneg_left hh (zero_le_one.trans hc')).trans_eq ?_)
    ring

theorem Near.mono (h : Near c e x y) (hc : c ≤ c') (he : e ≤ e')
    (hc' : 0 ≤ c') (he0 : 0 ≤ e) (hx : 0 ≤ x) (hy : 0 ≤ y) : Near c' e' x y :=
  ⟨h.1.trans (mul_le_mul hc (add_le_add le_rfl he) (add_nonneg hy he0) hc'),
    h.2.trans (mul_le_mul hc (add_le_add le_rfl he) (add_nonneg hx he0) hc')⟩

variable {X : Type} [MeasurableSpace X] {m d : ℕ} {M W δ : ℝ}

def avg (P : ProbabilityMeasure X) (F : X → ℝ) := ∫ x, F x ∂(P : Measure X)

theorem Test.avg_nonneg {F : X → ℝ} (h : Test M F) (P : ProbabilityMeasure X) :
    0 ≤ avg P F := integral_nonneg h.nonneg

structure Edge (M δ e : ℝ) (i : Idx m) (P Q : ProbabilityMeasure (Coeff m d)) : Prop where
  price : ∀ F, Test M F → Near (1+δ) e (avg P F) (avg Q F)
  same : ∀ F, Test M F → (∀ x y, Avoid i x y → F x = F y) → avg P F = avg Q F

theorem Edge.symm {i : Idx m} {P Q : ProbabilityMeasure (Coeff m d)}
    (h : Edge M δ e i P Q) : Edge M δ e i Q P :=
  ⟨fun F hf ↦ (h.price F hf).symm,fun F hf hh ↦ (h.same F hf hh).symm⟩

theorem Priced.step {F : Coeff m d → ℝ} (h : Priced M W F) (hδ : 0 ≤ δ)
    (P : ProbabilityMeasure (Coeff m d)) (s : Finset (Idx m)) (hs : s.Nonempty) :
    ∃ i ∈ s, ∀ Q : ProbabilityMeasure (Coeff m d), Edge M δ e i P Q →
      avg Q F ≤ (1 + δ*W/s.card)*avg P F + (1+δ)*e := by
  obtain ⟨D,hD,hl,ha,hb⟩ := h.del
  let L (i : Idx m) (w : Coeff m d) := F w - D i w
  have hm (i : Idx m) : Test M (L i) := h.toTest.sub (hD i) (hl i)
  let μ := (P : Measure (Coeff m d))
  have hsum : ∑ i ∈ s, avg P (L i) ≤ W * avg P F := by
    have hu (w : Coeff m d) : ∑ i ∈ s, L i w ≤ W * F w :=
      (sum_le_sum_of_subset_of_nonneg (subset_univ s)
        (fun i _ _ ↦ (hm i).nonneg w)).trans (hb w)
    have hi (i : Idx m) (_ : i ∈ s) := (hm i).int μ
    have hh := integral_mono (integrable_finsetSum s hi) ((h.toTest.int μ).const_mul W) hu
    rw [integral_finsetSum _ hi,integral_const_mul] at hh
    exact hh
  have hex : ∃ i ∈ s, (s.card:ℝ) * avg P (L i) ≤ W * avg P F := by
    by_contra! hx
    have hh := sum_lt_sum_of_nonempty hs hx
    rw [sum_const,nsmul_eq_mul,← mul_sum] at hh
    exact hh.not_ge (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _))
  obtain ⟨i,hi,hu⟩ := hex
  refine ⟨i,hi,?_⟩
  intro Q hQ
  have he (R : ProbabilityMeasure (Coeff m d)) :
      avg R (L i) = avg R F - avg R (D i) :=
    integral_sub (h.toTest.int _) ((hD i).int _)
  have hc := (hQ.price (L i) (hm i)).2
  rw [he Q,← hQ.same (D i) (hD i) (ha i)] at hc
  have hp : (0:ℝ) < s.card := Nat.cast_pos.mpr (card_pos.mpr hs)
  have hx : avg P (L i) ≤ W * avg P F / s.card :=
    (le_div_iff₀ hp).mpr (by rwa [mul_comm])
  have hy : δ * avg P (L i) ≤ δ*W/s.card * avg P F :=
    (mul_le_mul_of_nonneg_left hx hδ).trans_eq (by ring)
  linarith only [hc,hy,he P]

#print axioms Priced.step
end
end KiwiLean.P5d.Hybrid
