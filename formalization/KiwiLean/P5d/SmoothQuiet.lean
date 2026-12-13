import KiwiLean.P5d.SmoothNoise
import KiwiLean.P5d.SmoothDeletion

/-! A quiet added row implies the two robust comparisons needed at
each of the positive and negative gap scales. -/
namespace KiwiLean.P5d.Hybrid
open MeasureTheory ProbabilityTheory Finset KiwiLean.P5d.Haar
noncomputable section

variable {d k : ℕ} {F : ℕ → (ℕ → VectorD d) → ℕ}

def value (F : ℕ → (ℕ → VectorD d) → ℕ) (x : Coeff k d) : ℝ :=
  (F (2^k) (extendWord x) : ℝ)

theorem value_test (h : WordScore F) (k : ℕ) : Test ((2:ℝ)^k) (value (k := k) F) := by
  have hu : Measurable (F (2^k)) := measurable_of_Ici (h.measurable _)
  refine ⟨(measurable_of_countable (fun n : ℕ ↦ (n:ℝ))).comp (hu.comp (extendWord_measurable _)),fun _ ↦ Nat.cast_nonneg _,?_⟩
  intro x
  unfold value
  exact_mod_cast h.bound (2^k) (extendWord x)

theorem quiet_scores (hk : 0 < k) {z : Coeff k d} (hz : z ∉ loud d k)
    (x : Coeff k d) :
    (value (gapScore (168*(k:ℝ)^24)) x ≤ gain (84*(k:ℝ)^24) (noisy x z) ∧
      gain (84*(k:ℝ)^24) (noisy x z) ≤ value strictLis x) ∧
    (value weakLis x ≤ gain (-(36*(k:ℝ)^24)) (noisy x z) ∧
      gain (-(36*(k:ℝ)^24)) (noisy x z) ≤ value (gapScore (-(72*(k:ℝ)^24))) x) := by
  have hp : 0 < (k:ℝ)^24 := by positivity
  have hd (i : ℕ) (hi : i < 2^k) (r : Fin d) :=
    abs_le.mp (quiet_positions hk hz x hi r)
  constructor
  · constructor
    · apply Nat.cast_le.mpr
      obtain ⟨u,hu,hc,he⟩ := chain_attained (GapStep (168*(k:ℝ)^24)) (2^k)
        (walk (extendWord x))
      refine he.symm.trans_le (le_optimum
        (P := Chain (GapStep (84*(k:ℝ)^24)) (position (noisy x z))) hu ?_)
      intro i hi j hj hij r
      linarith only [hc _ hi _ hj hij r,(hd i (mem_range.mp (hu hi)) r).2,
        (hd j (mem_range.mp (hu hj)) r).1,hp]
    · apply Nat.cast_le.mpr
      obtain ⟨u,hu,hc,he⟩ := restricted_attained (84*(k:ℝ)^24) (range (2^k)) (noisy x z)
      refine he.symm.trans_le (le_optimum (P := Chain StrictStep (walk (extendWord x))) hu ?_)
      intro i hi j hj hij r
      linarith only [hc _ hi _ hj hij r,(hd i (mem_range.mp (hu hi)) r).1,
        (hd j (mem_range.mp (hu hj)) r).2,hp]
  · constructor
    · apply Nat.cast_le.mpr
      obtain ⟨u,hu,hc,he⟩ := chain_attained (· ≤ ·) (2^k) (walk (extendWord x))
      refine he.symm.trans_le (le_optimum
        (P := Chain (GapStep (-(36*(k:ℝ)^24))) (position (noisy x z))) hu ?_)
      intro i hi j hj hij r
      linarith only [hc _ hi _ hj hij r,(hd i (mem_range.mp (hu hi)) r).2,
        (hd j (mem_range.mp (hu hj)) r).1,hp]
    · apply Nat.cast_le.mpr
      obtain ⟨u,hu,hc,he⟩ := restricted_attained (-(36*(k:ℝ)^24)) (range (2^k)) (noisy x z)
      refine he.symm.trans_le (le_optimum
        (P := Chain (GapStep (-(72*(k:ℝ)^24))) (walk (extendWord x))) hu ?_)
      intro i hi j hj hij r
      linarith only [hc _ hi _ hj hij r,(hd i (mem_range.mp (hu hi)) r).1,
        (hd j (mem_range.mp (hu hj)) r).2,hp]

#print axioms quiet_scores
end
end KiwiLean.P5d.Hybrid
