import KiwiLean.R199.DivisorVariance

/-!
# Dense phase populations: restriction to prime multiples and overlap

After restricting to the multiples of a prime p, the target rotates
by the phase at p. All but bounded reciprocal mass preserve density
up to a fixed loss. At sufficiently close scales two dense populations
must contain a common integer, forcing their rotations to be close.
-/

namespace KiwiLean.R199

open Finset
noncomputable section

def bad (f : Phase) (X : ℝ) (u : ℂ) (t : ℝ) :=
  (segment ⌊X⌋₊).filter fun n => t < ‖1 + u*f.value n‖

def DenseAt (f : Phase) (X : ℝ) (u : ℂ) (t b : ℝ) : Prop :=
  ((bad f X u t).card:ℝ) ≤ b*X

namespace DenseAt

variable {f : Phase} {X Y t b : ℝ} {u v : ℂ}

theorem mono (d : DenseAt f X u t b) (hX : 0 ≤ X) {c : ℝ} (le : b ≤ c) :
    DenseAt f X u t c := le_trans d (mul_le_mul_of_nonneg_right le hX)

private theorem restriction_card {p : ℕ} (hp : p.Prime) (pos : 0 < X) :
    (bad f (X/p) (u*f.value p) t).card ≤ (multiples (bad f X u t) p).card := by
  have pp := hp.pos
  have pr : 0 < (p:ℝ) := by exact_mod_cast pp
  apply card_le_card_of_injOn (fun n => p*n)
  · intro n hn
    obtain ⟨mem, off⟩ := mem_filter.mp hn
    obtain ⟨lo, hi⟩ := mem_Icc.mp mem
    have bound := (Nat.cast_le.mpr hi).trans (Nat.floor_le (show 0 ≤ X/p by positivity))
    have high : ((p*n:ℕ):ℝ) ≤ X := by
      rw [Nat.cast_mul, mul_comm]
      exact (le_div_iff₀ pr).mp bound
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr
      ⟨Nat.mul_pos pp lo, Nat.le_floor high⟩, ?_⟩, dvd_mul_right _ _⟩
    rw [f.mul _ _ hp.ne_zero (Nat.one_le_iff_ne_zero.mp lo), ← mul_assoc]
    exact off
  · intro n _ m _ e
    exact Nat.eq_of_mul_eq_mul_left pp e

/-- Exceptional primes can depend on the initial scale and phase.
Their total reciprocal mass is bounded by an absolute constant. -/
theorem restrict (d : DenseAt f X u t b) (pos : 0 < X) :
    ∃ B : Finset ℕ, mass B ≤ 120000 ∧
      ∀ p : ℕ, p.Prime → (p:ℝ) ≤ X → p ∉ B →
        DenseAt f (X/p) (u*f.value p) t (b+1/200) := by
  classical
  let B := (Nat.primesLE ⌊X⌋₊).filter fun p : ℕ => ¬ DenseAt f (X/p) (u*f.value p) t (b+1/200)
  refine ⟨B, ?_, ?_⟩
  · have over (p : ℕ) (hp : p ∈ B) :
        (b+1/200)*(X/p) ≤ ((multiples (bad f X u t) p).card:ℝ) := by
      obtain ⟨mem, off⟩ := mem_filter.mp hp
      exact (le_of_not_ge off).trans (Nat.cast_le.mpr
        (restriction_card (Nat.prime_of_mem_primesLE mem) pos))
    have bound := exceptional_mass (δ := 1/200) pos (filter_subset _ _) d
      (show B ⊆ Nat.primesLE ⌊X⌋₊ from filter_subset _ _) (by norm_num) over
    norm_num at bound
    exact bound
  · intro p prime le out
    by_contra fail
    exact out (mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor le, prime⟩, fail⟩)

private theorem close_of_meet {n : ℕ} (hu : ‖1 + u*f.value n‖ ≤ t)
    (hv : ‖1 + v*f.value n‖ ≤ t) : ‖u-v‖ ≤ 2*t := by
  have eq : (1 + u*f.value n) - (1 + v*f.value n) = (u-v)*f.value n := by ring
  have h := (norm_sub_le (1 + u*f.value n) (1 + v*f.value n)).trans (add_le_add hu hv)
  rwa [eq, norm_mul, f.unit, mul_one, ← two_mul] at h

private theorem close_of_le (dx : DenseAt f X u t (19/100)) (dy : DenseAt f Y v t (19/100))
    (large : 100 ≤ X) (lo : X ≤ Y) (hi : Y ≤ 21/5*X) : ‖u-v‖ ≤ 2*t := by
  by_contra! contra
  have sub : segment ⌊X⌋₊ ⊆ bad f X u t ∪ bad f Y v t := by
    intro n hn
    by_cases h : t < ‖1 + u*f.value n‖
    · exact mem_union_left _ (mem_filter.mpr ⟨hn, h⟩)
    · apply mem_union_right
      have ny : n ∈ segment ⌊Y⌋₊ :=
        mem_Icc.mpr ⟨(mem_Icc.mp hn).1, (mem_Icc.mp hn).2.trans (Nat.floor_mono lo)⟩
      exact mem_filter.mpr ⟨ny, lt_of_not_ge (fun hv =>
        contra.not_ge (close_of_meet (le_of_not_gt h) hv))⟩
  have c := (card_le_card sub).trans (card_union_le _ _)
  rw [card_segment] at c
  have cnt : (⌊X⌋₊:ℝ) ≤ ((bad f X u t).card:ℝ) + (bad f Y v t).card := by exact_mod_cast c
  unfold DenseAt at dx dy
  linarith [Nat.lt_floor_add_one X]

theorem close (dx : DenseAt f X u t (19/100)) (dy : DenseAt f Y v t (19/100))
    (bigX : 100 ≤ X) (bigY : 100 ≤ Y) (lo : X ≤ 21/5*Y) (hi : Y ≤ 21/5*X) :
    ‖u-v‖ ≤ 2*t := by
  rcases le_total X Y with le | le
  · exact close_of_le dx dy bigX le hi
  · rw [norm_sub_rev]
    exact close_of_le dy dx bigY le lo

end DenseAt
end
end KiwiLean.R199
