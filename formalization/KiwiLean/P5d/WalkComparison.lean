import KiwiLean.P5d.WordComparison
import KiwiLean.P5d.WalkTails

/-! Removing an initial segment amounts to a constant translation.
Consequently both walk statistics have the two-sided dyadic comparison. -/
namespace KiwiLean.P5d
open MeasureTheory ProbabilityTheory Finset Filter Real
noncomputable section

variable {d : ℕ}

theorem walk_cut (x : ℕ → VectorD d) (k i : ℕ) :
    walk x (k+i) = walk x k + walk (shiftWord k x) i :=
  sum_range_add x k i

theorem chain_shift_le (R : VectorD d → VectorD d → Prop)
    (ht : ∀ z u v, R u v → R (z+u) (z+v)) (k m : ℕ) (x : ℕ → VectorD d) :
    chainLength R m (walk (shiftWord k x)) ≤ chainLength R (k+m) (walk x) := by
  obtain ⟨s,hs,hc,he⟩ := chain_attained R m (walk (shiftWord k x))
  let t := s.image (fun i ↦ k+i)
  have ht' : t ⊆ range (k+m) := by
    intro i hi
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (Nat.add_lt_add_left (mem_range.mp (hs hl)) k)
  have hc' : Chain R (walk x) t := by
    intro i hi j hj hij
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hi
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hj
    rw [walk_cut,walk_cut]
    exact ht _ _ _ (hc _ hl _ hr (Nat.lt_of_add_lt_add_left hij))
  have hcard : t.card = s.card :=
    card_image_of_injOn (fun _ _ _ _ e ↦ Nat.add_left_cancel e)
  rw [← he,← hcard]
  exact le_optimum ht' hc'

theorem strict_shift_le (k m : ℕ) (x : ℕ → VectorD d) :
    strictLis m (shiftWord k x) ≤ strictLis (k+m) x :=
  chain_shift_le StrictStep (fun _ _ _ h r ↦ add_lt_add_right (h r) _) k m x

theorem weak_shift_le (k m : ℕ) (x : ℕ → VectorD d) :
    weakLis m (shiftWord k x) ≤ weakLis (k+m) x :=
  chain_shift_le (· ≤ ·) (fun _ _ _ h ↦ add_le_add_right h _) k m x

theorem strict_nonempty {n : ℕ} (hn : 0 < n) (x : ℕ → VectorD d) : 0 < strictLis n x := by
  have hs : ({0} : Finset ℕ) ⊆ range n := singleton_subset_iff.mpr (mem_range.mpr hn)
  have hc : Chain StrictStep (walk x) {0} := by simp [Chain]
  exact (show 0 < ({0} : Finset ℕ).card by simp).trans_le (le_optimum hs hc)

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℕ → VectorD d}

theorem WalkIID.ae_strict (h : WalkIID X μ) :
    ∀ᵐ ω ∂μ, ∀ᶠ m : ℕ in atTop,
      wordMean strictLis X μ (2^m) ≤ 8 * (⌈6 * log (m:ℝ)⌉₊:ℝ) * (strictLis (2^m) (X ω):ℝ) ∧
      (strictLis (2^m) (X ω):ℝ) ≤ 3 * (⌈6 * log (m:ℝ)⌉₊:ℝ) * wordMean strictLis X μ (2^m) :=
  (strict_wordScore d).ae_comparison h.word (fun _ hn ↦ strict_nonempty hn) strict_shift_le

theorem WalkIID.ae_weak (h : WalkIID X μ) :
    ∀ᵐ ω ∂μ, ∀ᶠ m : ℕ in atTop,
      wordMean weakLis X μ (2^m) ≤ 8 * (⌈6 * log (m:ℝ)⌉₊:ℝ) * (weakLis (2^m) (X ω):ℝ) ∧
      (weakLis (2^m) (X ω):ℝ) ≤ 3 * (⌈6 * log (m:ℝ)⌉₊:ℝ) * wordMean weakLis X μ (2^m) :=
  (weak_wordScore d).ae_comparison h.word
    (fun n hn x ↦ (strict_nonempty hn x).trans_le (strict_le_weak n x)) weak_shift_le

theorem WalkIID.strict_lower_blocks (h : WalkIID X μ) {m : ℕ} (hm : 0 < m) (j : ℕ) :
    μ.real {ω | (strictLis (j*m) (X ω):ℝ) < wordMean strictLis X μ m / 2} ≤ (3/4:ℝ)^j :=
  (strict_wordScore d).lower_blocks h.word strict_shift_le
    ((strict_wordScore d).mean_pos h.measurable (strict_nonempty hm)) j

#print axioms WalkIID.ae_strict
#print axioms WalkIID.ae_weak
#print axioms WalkIID.strict_lower_blocks
end
end KiwiLean.P5d
