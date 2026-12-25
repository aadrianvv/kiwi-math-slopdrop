import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring

/-! Reindex an endpoint of the finite Kac polynomial by the actual pairs
in the dyadic coupling. We count the blocks using the number of pairs m,
so the cutoff is R = 2m+2. The weight may read the sites forwards or
backwards. The two summands of the finite sum type use exactly the
position and letter formulas of SignedBlockTransform. -/

set_option autoImplicit false
namespace KiwiLean.R033
open Finset

/-- Block i starts at coefficient 2*(2^i-1), i.e. at site 2^(i+1). -/
def firstPair (i : ℕ) : ℕ := 2 ^ i - 1

/-- Only the last occupied block can have fewer than 2^i pairs. -/
def retainedPairs (m i : ℕ) : ℕ := min (2 ^ i) (m - firstPair i)

def endpointBlocks (m : ℕ) : ℕ := if m = 0 then 0 else m.log2 + 1

theorem endpointBlocks_spec (m i : ℕ) :
    i < endpointBlocks m ↔ 2 ^ i ≤ m := by
  by_cases h : m = 0
  · simp [endpointBlocks, h]
  · simp only [endpointBlocks, ite_eq_right h, Nat.lt_succ_iff, Nat.le_log2 h]

theorem retainedPairs_bounds {m i : ℕ} (hi : i < endpointBlocks m) :
    0 < retainedPairs m i ∧ retainedPairs m i ≤ 2 ^ i ∧
    firstPair i + retainedPairs m i ≤ m := by
  have := (endpointBlocks_spec m i).mp hi
  have := Nat.pow_pos (n := i) (show 0 < 2 by decide)
  unfold retainedPairs firstPair
  omega

theorem retainedPairs_cut (m i : ℕ) :
    min m (firstPair i) + retainedPairs m i = min m (firstPair (i+1)) := by
  have := Nat.pow_pos (n := i) (show 0 < 2 by decide)
  unfold retainedPairs firstPair
  rw [pow_succ]
  omega

variable {A : Type*} [CommRing A]

private theorem pair_partition (m k : ℕ) (f : ℕ → A) :
    (∑ j ∈ range (min m (firstPair k)), f j) =
      ∑ i ∈ range k, ∑ j ∈ range (retainedPairs m i), f (firstPair i + j) := by
  induction k with
  | zero => simp [firstPair]
  | succ k ih =>
    rw [sum_range_succ, ← ih, ← retainedPairs_cut, sum_range_add]
    by_cases h : firstPair k ≤ m
    · rw [min_eq_right h]
    · have h0 : retainedPairs m k = 0 := by
        simp [retainedPairs, Nat.sub_eq_zero_of_le (le_of_not_ge h)]
      simp [h0]

private theorem sum_pairs (m : ℕ) (f : ℕ → A) :
    (∑ j ∈ range (2*m), f j) = ∑ j ∈ range m, (f (2*j) + f (2*j+1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ]
    exact add_assoc ..

/-- This is definitionally the sum using signPosition and signLetter.
The coefficient inputs are indexed locally within their parity. -/
def pairedCellRead (r : ℕ) (q : A) (u v : ℕ → A) (s : A) (w : A → A) : A :=
  ∑ j : Fin r ⊕ Fin r,
    w (Sum.elim (fun k : Fin r => q + 2*(k.val : A))
      (fun k : Fin r => q + 2*(k.val : A) + 1) j) *
    Sum.elim (fun k : Fin r => u k.val) (fun k : Fin r => s*v k.val) j

theorem pairedCellRead_eq (r : ℕ) (q : A) (u v : ℕ → A) (s : A) (w : A → A) :
    pairedCellRead r q u v s w = ∑ j ∈ range r,
      (w (q + 2*(j : A))*u j + w (q + 2*(j : A) + 1)*(s*v j)) := by
  rw [pairedCellRead, Fintype.sum_sum_type, sum_add_distrib]
  exact congrArg₂ (· + ·)
    (Fin.sum_univ_eq_sum_range (fun j => w (q + 2*(j : A))*u j) r)
    (Fin.sum_univ_eq_sum_range (fun j => w (q + 2*(j : A) + 1)*(s*v j)) r)

private theorem firstPair_position (i j : ℕ) :
    ((2 * (firstPair i + j) : ℕ) : A) + 2 = 2^(i+1) + 2*(j : A) := by
  have E : firstPair i + 1 = 2^i := by
    exact Nat.sub_add_cancel (Nat.pow_pos (by decide))
  have C : (firstPair i : A) + 1 = 2^i := by
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] using
      congrArg (Nat.cast : ℕ → A) E
  rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, pow_succ, ← C]
  ring

/-- Decompose the true endpoint polynomial into occupied blocks. Only
the entries below the cutoff are constrained, so the remaining entries
can be sampled on the original full blocks before the cutoff is chosen. -/
theorem dyadic_endpoint_read (m : ℕ) (a : ℕ → A) (u v : ℕ → ℕ → A)
    (hu : ∀ i < endpointBlocks m, ∀ j < retainedPairs m i,
      u i j = a (2*(firstPair i + j)))
    (hv : ∀ i < endpointBlocks m, ∀ j < retainedPairs m i,
      v i j = a (2*(firstPair i + j)+1))
    {s : A} (hs : s^2 = 1) (w : A → A) :
    (∑ j ∈ range (2*m), w ((j : A)+2)*(s^j*a j)) =
      ∑ i ∈ range (endpointBlocks m),
        pairedCellRead (retainedPairs m i) (2^(i+1)) (u i) (v i) s w := by
  have end_le : m ≤ firstPair (endpointBlocks m) := by
    have := mt (endpointBlocks_spec m (endpointBlocks m)).mpr (lt_irrefl _)
    unfold firstPair
    omega
  rw [sum_pairs, ← min_eq_left end_le, pair_partition]
  rw [min_eq_left end_le]
  apply sum_congr rfl
  intro i hi
  rw [pairedCellRead_eq]
  apply sum_congr rfl
  intro j hj
  have se (k : ℕ) : s^(2*k) = 1 := by rw [pow_mul, hs, one_pow]
  have sp (k : ℕ) : s^(2*k+1) = s := by rw [pow_succ, se, one_mul]
  rw [hu i (mem_range.mp hi) j (mem_range.mp hj), hv i (mem_range.mp hi) j (mem_range.mp hj),
    sp, se, one_mul, Nat.cast_add, Nat.cast_one, add_right_comm _ (1 : A) 2,
    firstPair_position]

/-- Read one original coefficient from the array of full coupled blocks.
The construction is independent of the degree and truncation point. -/
def endpointFromBlocks (u v : ℕ → ℕ → A) (j : ℕ) : A :=
  let k := j / 2
  let i := (k+1).log2
  if j % 2 = 0 then u i (k - firstPair i) else v i (k - firstPair i)

omit [CommRing A] in
theorem endpointFromBlocks_pair (u v : ℕ → ℕ → A) {i j : ℕ} (hj : j < 2^i) :
    endpointFromBlocks u v (2*(firstPair i + j)) = u i j ∧
    endpointFromBlocks u v (2*(firstPair i + j)+1) = v i j := by
  have B : (firstPair i + j + 1).log2 = i := by
    have := Nat.pow_pos (n := i) (show 0 < 2 by decide)
    have h : firstPair i + j + 1 ≠ 0 := by omega
    have low : 2^i ≤ firstPair i + j + 1 := by unfold firstPair; omega
    have high : firstPair i + j + 1 < 2^(i+1) := by
      unfold firstPair
      rw [pow_succ]
      omega
    exact le_antisymm (Nat.le_of_lt_succ ((Nat.log2_lt h).mpr high)) ((Nat.le_log2 h).mpr low)
  let k := firstPair i + j
  have d0 : 2*k / 2 = k := by omega
  have d1 : (2*k+1) / 2 = k := by omega
  have m0 : 2*k % 2 = 0 := by omega
  have m1 : (2*k+1) % 2 ≠ 0 := by omega
  change endpointFromBlocks u v (2*k) = _ ∧ endpointFromBlocks u v (2*k+1) = _
  simp only [endpointFromBlocks, d0, d1, ite_eq_left m0, ite_eq_right m1]
  simp [k, B]

/-- Add the physical block errors over the exact range of occupied
blocks. Choose w y = pulse t y for the own ordering and w y =
pulse t (n+4-y) with zero reference for the opposite ordering. -/
theorem dyadic_endpoint_price [LinearOrder A] [IsOrderedRing A]
    (m : ℕ) (u v : ℕ → ℕ → A) {s : A} (hs : s^2 = 1) (w : A → A)
    (ref cost : ℕ → ℕ → A)
    (price : ∀ i < endpointBlocks m, ∀ r : ℕ, 0 < r → r ≤ 2^i →
      |pairedCellRead r (2^(i+1)) (u i) (v i) s w - ref i r| ≤ cost i r) :
    |(∑ j ∈ range (2*m), w ((j : A)+2)*(s^j*endpointFromBlocks u v j)) -
      ∑ i ∈ range (endpointBlocks m), ref i (retainedPairs m i)| ≤
      ∑ i ∈ range (endpointBlocks m), cost i (retainedPairs m i) := by
  have both (i : ℕ) (hi : i < endpointBlocks m) (j : ℕ) (hj : j < retainedPairs m i) :=
    endpointFromBlocks_pair u v (hj.trans_le (retainedPairs_bounds hi).2.1)
  rw [dyadic_endpoint_read m _ u v (fun i hi j hj => (both i hi j hj).1.symm)
    (fun i hi j hj => (both i hi j hj).2.symm) hs w, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i hi
  obtain ⟨hp, hl, _⟩ := retainedPairs_bounds (mem_range.mp hi)
  exact price i (mem_range.mp hi) _ hp hl

theorem kac_middle_count {n : ℕ} (hn : Even n) :
    let m := n / 4
    (Icc (2*m) (n-2*m)).card = 1 ∨ (Icc (2*m) (n-2*m)).card = 3 := by
  simp only [Nat.card_Icc]
  rw [Nat.even_iff] at hn
  omega

variable [LinearOrder A] [IsStrictOrderedRing A]

/-- Every middle coefficient is at physical distance at least R from
either end, so the common price is the weight at R times its ℓ¹ mass. -/
theorem kac_middle_price (n m : ℕ) (a : ℕ → A) {s : A} (hs : s^2 = 1)
    (w : A → A) (mono : Antitone w) (pos : ∀ x, 0 ≤ w x) :
    |∑ j ∈ Icc (2*m) (n-2*m), w ((j : A)+2)*(s^j*a j)| ≤
      w (2*(m : A)+2) * ∑ j ∈ Icc (2*m) (n-2*m), |a j| := by
  have one : |s| = 1 := by rcases sq_eq_one_iff.mp hs with h | h <;> simp [h]
  apply (abs_sum_le_sum_abs _ _).trans
  rw [mul_sum]
  apply sum_le_sum
  intro j hj
  have lo : 2*(m : A) ≤ (j : A) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using Nat.cast_le (α := A) |>.mpr (mem_Icc.mp hj).1
  rw [abs_mul, abs_mul, abs_of_nonneg (pos _), abs_pow, one, one_pow, one_mul]
  exact mul_le_mul_of_nonneg_right (mono (add_le_add_left lo _)) (abs_nonneg _)

/-- Aggregate the two dyadic bounds and the middle price on the right
side of three_piece_Kac. The reference is present on the own side only.
No stochastic assumptions are needed once the two block bounds hold. -/
theorem dyadic_kac_transfer (n m : ℕ) (u v u' v' : ℕ → ℕ → A) (a : ℕ → A)
    {s : A} (hs : s^2 = 1) (w : A → A) (mono : Antitone w) (pos : ∀ x, 0 ≤ w x)
    (ref own far : ℕ → ℕ → A)
    (hown : ∀ i < endpointBlocks m, ∀ r : ℕ, 0 < r → r ≤ 2^i →
      |pairedCellRead r (2^(i+1)) (u i) (v i) s w - ref i r| ≤ own i r)
    (hfar : ∀ i < endpointBlocks m, ∀ r : ℕ, 0 < r → r ≤ 2^i →
      |pairedCellRead r (2^(i+1)) (u' i) (v' i) s (fun y => w ((n : A)+4-y))| ≤ far i r) :
    |(∑ j ∈ range (2*m), w ((j : A)+2)*(s^j*endpointFromBlocks u v j)) +
      (∑ j ∈ Icc (2*m) (n-2*m), w ((j : A)+2)*(s^j*a j)) +
      (∑ j ∈ range (2*m), w ((n : A)+4-((j : A)+2))*(s^j*endpointFromBlocks u' v' j)) -
      ∑ i ∈ range (endpointBlocks m), ref i (retainedPairs m i)| ≤
      (∑ i ∈ range (endpointBlocks m), own i (retainedPairs m i)) +
      w (2*(m : A)+2) * (∑ j ∈ Icc (2*m) (n-2*m), |a j|) +
      (∑ i ∈ range (endpointBlocks m), far i (retainedPairs m i)) := by
  have left := dyadic_endpoint_price m u v hs w ref own hown
  have middle := kac_middle_price n m a hs w mono pos
  have right := dyadic_endpoint_price m u' v' hs (fun y => w ((n : A)+4-y))
    (fun _ _ => 0) far (by simpa only [sub_zero] using hfar)
  simp only [sum_const_zero, sub_zero] at right
  rw [add_sub_right_comm, add_sub_right_comm]
  exact (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add left middle)) right)

#print axioms dyadic_endpoint_read
#print axioms dyadic_endpoint_price
#print axioms kac_middle_count
#print axioms dyadic_kac_transfer
end KiwiLean.R033
