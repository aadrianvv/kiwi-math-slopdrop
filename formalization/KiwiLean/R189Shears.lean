module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NoncommRing

@[expose] public section

/-!
# R189: integer shears (verified component statements)

This file concerns the finite upper-unitriangular construction in SHEARS.md.
It proves the constructive entrywise theorem for an integer right multiplier.
It does not assert a well-conditioned Gram–Schmidt flag for a general lattice.
-/

namespace KiwiLean.R189

open Matrix

abbrev Mat (n : ℕ) (R : Type*) := Matrix (Fin n) (Fin n) R

section Algebra

variable {n : ℕ} {R : Type*} [Ring R]

/-- Every nonzero entry advances at least d coordinates to the right. -/
def MinGap (d : ℕ) (X : Mat n R) : Prop :=
  ∀ i j : Fin n, j.val < i.val + d → X i j = 0

/-- All nonzero entries are strictly upper, from parity p to the other parity. -/
def CrossSupport (p : ℕ) (X : Mat n R) : Prop :=
  ∀ i j : Fin n, X i j ≠ 0 → i.val < j.val ∧ i.val % 2 = p ∧ j.val % 2 ≠ p

theorem MinGap.mono {a b : ℕ} {X : Mat n R}
    (h : MinGap b X) (hab : a ≤ b) : MinGap a X := by
  intro i j below
  exact h i j (by omega)

theorem MinGap.add {d : ℕ} {X Y : Mat n R}
    (hX : MinGap d X) (hY : MinGap d Y) : MinGap d (X + Y) := by
  intro i j below
  simp only [Matrix.add_apply, hX i j below, hY i j below, add_zero]

theorem MinGap.sub {d : ℕ} {X Y : Mat n R}
    (hX : MinGap d X) (hY : MinGap d Y) : MinGap d (X - Y) := by
  intro i j below
  simp only [Matrix.sub_apply, hX i j below, hY i j below, sub_zero]

theorem MinGap.neg {d : ℕ} {X : Mat n R} (hX : MinGap d X) : MinGap d (-X) := by
  intro i j below
  simp only [Matrix.neg_apply, hX i j below, neg_zero]

theorem MinGap.mul {a b : ℕ} {X Y : Mat n R}
    (hX : MinGap a X) (hY : MinGap b Y) : MinGap (a + b) (X * Y) := by
  intro i j below
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases firstShort : k.val < i.val + a
  · rw [hX i k firstShort, zero_mul]
  · have secondShort : j.val < k.val + b := by omega
    rw [hY k j secondShort, mul_zero]

theorem CrossSupport.minGap {p : ℕ} {X : Mat n R} (support : CrossSupport p X) :
    MinGap 1 X := by
  intro i j below
  by_contra nz
  have above := (support i j nz).1
  omega

theorem CrossSupport.squareZero {p : ℕ} {X : Mat n R} (support : CrossSupport p X) :
    X * X = 0 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases leftZero : X i k = 0
  · rw [leftZero, zero_mul]
  · have rightZero : X k j = 0 := by
      by_contra rightNonzero
      exact (support i k leftZero).2.2 ((support k j rightNonzero).2.1)
    rw [rightZero, mul_zero]

/-- The diagonal is 1 and everything below it is 0. -/
def UpperUnitriangular (X : Mat n R) : Prop := MinGap 1 (X - 1)

theorem upperUnitriangular_iff_entries (X : Mat n R) :
    UpperUnitriangular X ↔ ∀ i j : Fin n, j ≤ i → X i j = (1 : Mat n R) i j := by
  constructor
  · intro h i j hij
    have d := h i j (by omega)
    exact sub_eq_zero.mp d
  · intro h i j below
    rw [Matrix.sub_apply, h i j (by omega), sub_self]

theorem UpperUnitriangular.mul {X Y : Mat n R}
    (hX : UpperUnitriangular X) (hY : UpperUnitriangular Y) :
    UpperUnitriangular (X * Y) := by
  unfold UpperUnitriangular at *
  rw [show X * Y - 1 = ((X - 1) + (Y - 1)) + (X - 1) * (Y - 1) by noncomm_ring]
  exact (hX.add hY).add ((hX.mul hY).mono (by decide))

private theorem onePlusOneMinus {X : Mat n R} (squareZero : X * X = 0) :
    (1 + X) * (1 - X) = 1 := by
  calc
    _ = 1 - X * X := by noncomm_ring
    _ = 1 := by rw [squareZero, sub_zero]

private theorem oneMinusOnePlus {X : Mat n R} (squareZero : X * X = 0) :
    (1 - X) * (1 + X) = 1 := by
  calc
    _ = 1 - X * X := by noncomm_ring
    _ = 1 := by rw [squareZero, sub_zero]

/-- The conjugate used in each of the two interleaved factors of SHEARS.md. -/
def conjugate (L M : Mat n R) : Mat n R := (1 + L) * M * (1 - L)

/-- Formula (1) of SHEARS.md. -/
def shearProduct (M N L Rr : Mat n R) : Mat n R :=
  (1 + conjugate L M) * (1 + conjugate Rr N)

/-- The explicit candidate inverse, before any use of matrix inversion. -/
def shearInverse (M N L Rr : Mat n R) : Mat n R :=
  (1 - conjugate Rr N) * (1 - conjugate L M)

theorem conjugate_squareZero {L M : Mat n R} (hL : L * L = 0) (hM : M * M = 0) :
    conjugate L M * conjugate L M = 0 := by
  calc
    _ = (1 + L) * M * ((1 - L) * (1 + L)) * M * (1 - L) := by
      unfold conjugate
      noncomm_ring
    _ = 0 := by rw [oneMinusOnePlus hL, mul_one, mul_assoc (1 + L) M M, hM, mul_zero, zero_mul]

theorem shearInverse_twoSided {M N L Rr : Mat n R}
    (hM : M * M = 0) (hN : N * N = 0) (hL : L * L = 0) (hR : Rr * Rr = 0) :
    shearProduct M N L Rr * shearInverse M N L Rr = 1 ∧
      shearInverse M N L Rr * shearProduct M N L Rr = 1 := by
  let A := conjugate L M
  let B := conjugate Rr N
  have A0 : A * A = 0 := conjugate_squareZero hL hM
  have B0 : B * B = 0 := conjugate_squareZero hR hN
  change (1 + A) * (1 + B) * ((1 - B) * (1 - A)) = 1 ∧
    (1 - B) * (1 - A) * ((1 + A) * (1 + B)) = 1
  constructor
  · calc
      _ = (1 + A) * ((1 + B) * (1 - B)) * (1 - A) := by noncomm_ring
      _ = 1 := by rw [onePlusOneMinus B0, mul_one, onePlusOneMinus A0]
  · calc
      _ = (1 - B) * ((1 - A) * (1 + A)) * (1 + B) := by noncomm_ring
      _ = 1 := by rw [oneMinusOnePlus A0, mul_one, oneMinusOnePlus B0]

theorem shearProduct_sixFactors {M N L Rr : Mat n R} (hL : L * L = 0) (hR : Rr * Rr = 0) :
    shearProduct M N L Rr =
      (1 + L) * (1 + M) * (1 - L) * ((1 + Rr) * (1 + N) * (1 - Rr)) := by
  have expand (A T : Mat n R) : (1 + T) * (1 + A) * (1 - T) =
      (1 + T) * (1 - T) + conjugate T A := by
    unfold conjugate
    noncomm_ring
  rw [expand M L, expand N Rr, onePlusOneMinus hL, onePlusOneMinus hR]
  rfl

theorem shearInverse_sixFactors {M N L Rr : Mat n R} (hL : L * L = 0) (hR : Rr * Rr = 0) :
    shearInverse M N L Rr =
      (1 + Rr) * (1 - N) * (1 - Rr) * ((1 + L) * (1 - M) * (1 - L)) := by
  have expand (A T : Mat n R) : (1 + T) * (1 - A) * (1 - T) =
      (1 + T) * (1 - T) - conjugate T A := by
    unfold conjugate
    noncomm_ring
  rw [expand N Rr, expand M L, onePlusOneMinus hR, onePlusOneMinus hL]
  rfl

theorem conjugate_minGap {L M : Mat n R} (hL : MinGap 1 L) (hM : MinGap 1 M) :
    MinGap 1 (conjugate L M) := by
  rw [show conjugate L M = M + L * M - M * L - L * M * L by
    unfold conjugate
    noncomm_ring]
  exact ((hM.add ((hL.mul hM).mono (by decide))).sub ((hM.mul hL).mono (by decide))).sub
    (((hL.mul hM).mul hL).mono (by decide))

theorem shearProductAndInverse_areUpperUnitriangular {M N L Rr : Mat n R}
    (hM : MinGap 1 M) (hN : MinGap 1 N) (hL : MinGap 1 L) (hR : MinGap 1 Rr) :
    UpperUnitriangular (shearProduct M N L Rr) ∧ UpperUnitriangular (shearInverse M N L Rr) := by
  have plus {X : Mat n R} (hX : MinGap 1 X) : UpperUnitriangular (1 + X) := by
    unfold UpperUnitriangular
    rw [show (1 : Mat n R) + X - 1 = X by noncomm_ring]
    exact hX
  have minus {X : Mat n R} (hX : MinGap 1 X) : UpperUnitriangular (1 - X) := by
    unfold UpperUnitriangular
    rw [show (1 : Mat n R) - X - 1 = -X by noncomm_ring]
    exact hX.neg
  exact ⟨(plus (conjugate_minGap hL hM)).mul (plus (conjugate_minGap hR hN)),
    (minus (conjugate_minGap hR hN)).mul (minus (conjugate_minGap hL hM))⟩

/-- The actual two parity classes in SHEARS.md, with indices starting at zero. -/
theorem interleavedSquareZeroFactors {M N L Rr : Mat n R}
    (hM : CrossSupport 0 M) (hN : CrossSupport 1 N)
    (hL : CrossSupport 1 L) (hR : CrossSupport 0 Rr) :
    conjugate L M * conjugate L M = 0 ∧ conjugate Rr N * conjugate Rr N = 0 ∧
      UpperUnitriangular (shearProduct M N L Rr) ∧
      UpperUnitriangular (shearInverse M N L Rr) ∧
      shearProduct M N L Rr * shearInverse M N L Rr = 1 ∧
      shearInverse M N L Rr * shearProduct M N L Rr = 1 := by
  have inv := shearInverse_twoSided hM.squareZero hN.squareZero hL.squareZero hR.squareZero
  have upper := shearProductAndInverse_areUpperUnitriangular hM.minGap hN.minGap hL.minGap hR.minGap
  exact ⟨conjugate_squareZero hL.squareZero hM.squareZero,
    conjugate_squareZero hR.squareZero hN.squareZero, upper.1, upper.2, inv.1, inv.2⟩

end Algebra

section Rounding

/-- Odd-layer rounding, with the shift used on the first superdiagonal. -/
theorem roundOddEntry (c : ℝ) (first : Bool) :
    ∃ t : ℝ, (if first then 1 else 0) ≤ t ∧ t < (if first then 2 else 1) ∧
      ∃ z : ℤ, c + t = (z : ℝ) := by
  have nonneg : 0 ≤ Int.fract (-c) := Int.fract_nonneg _
  have ltOne : Int.fract (-c) < 1 := Int.fract_lt_one _
  have sumFloor := Int.fract_add_floor (-c)
  cases first
  · refine ⟨Int.fract (-c), nonneg, ltOne, -⌊-c⌋, ?_⟩
    rw [Int.cast_neg]
    linarith
  · have lower : (1 : ℝ) ≤ Int.fract (-c) + 1 := by linarith
    have upper : Int.fract (-c) + 1 < 2 := by linarith
    refine ⟨Int.fract (-c) + 1, lower, upper, -⌊-c⌋ + 1, ?_⟩
    push_cast
    linarith

/-- Left-to-right rounding of the path in formula (3), with the first entry set to zero.
Use a prefix of this sequence for a finite even layer. -/
noncomputable def roundEvenPath (c p q : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | i + 1 => Int.fract (c i + q i * roundEvenPath c p q i) / p i

theorem roundEvenPath_bounds {c p q : ℕ → ℝ} (pLower : ∀ i, 1 ≤ p i) (i : ℕ) :
    0 ≤ roundEvenPath c p q i ∧ roundEvenPath c p q i < 1 := by
  cases i with
  | zero =>
    simp [roundEvenPath]
  | succ i =>
    have pPos : 0 < p i := lt_of_lt_of_le zero_lt_one (pLower i)
    simp only [roundEvenPath]
    refine ⟨div_nonneg (Int.fract_nonneg _) pPos.le, (div_lt_iff₀ pPos).2 ?_⟩
    rw [one_mul]
    exact lt_of_lt_of_le (Int.fract_lt_one _) (pLower i)

theorem roundEvenPath_integral {c p q : ℕ → ℝ} (pLower : ∀ i, 1 ≤ p i) (i : ℕ) :
    ∃ z : ℤ, c i + q i * roundEvenPath c p q i - p i * roundEvenPath c p q (i + 1) = (z : ℝ) := by
  let w := c i + q i * roundEvenPath c p q i
  have pNe : p i ≠ 0 := (lt_of_lt_of_le zero_lt_one (pLower i)).ne'
  refine ⟨⌊w⌋, ?_⟩
  have cancel : p i * (Int.fract w / p i) = Int.fract w := by
    rw [mul_comm, div_mul_cancel₀ _ pNe]
  change w - p i * (Int.fract w / p i) = (⌊w⌋ : ℝ)
  rw [cancel]
  linarith [Int.fract_add_floor w]

end Rounding


section Perturbation

variable {n : ℕ} {R : Type*} [Ring R]

/-- Every nonzero entry is on exactly the chosen superdiagonal. -/
def ExactGap (d : ℕ) (X : Mat n R) : Prop :=
  ∀ i j : Fin n, j.val ≠ i.val + d → X i j = 0

theorem ExactGap.minGap {d : ℕ} {X : Mat n R} (h : ExactGap d X) : MinGap d X := by
  intro i j below
  exact h i j (by omega)

/-- A contribution to the product with an exact left offset has a unique intermediate index. -/
theorem mul_of_exactGap_left {d : ℕ} {X Y : Mat n R} (hX : ExactGap d X)
    (i j k : Fin n) (atOffset : k.val = i.val + d) : (X * Y) i j = X i k * Y k j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single k]
  · intro l _ different
    have off : l.val ≠ i.val + d := fun h => different (Fin.ext (h.trans atOffset.symm))
    rw [hX i l off, zero_mul]
  · simp

/-- Dually, an exact right offset determines the unique intermediate index. -/
theorem mul_of_exactGap_right {d : ℕ} {X Y : Mat n R} (hY : ExactGap d Y)
    (i j k : Fin n) (atOffset : j.val = k.val + d) : (X * Y) i j = X i k * Y k j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single k]
  · intro l _ different
    have off : j.val ≠ l.val + d := by
      intro h
      exact different (Fin.ext (by omega))
    rw [hY l j off, mul_zero]
  · simp

/-- Changes of the middle factor propagate to first order with coefficient one. -/
private theorem middleRemainder {h : ℕ} {L M D : Mat n R}
    (hL : MinGap 1 L) (hD : MinGap h D) :
    MinGap (h + 1) (conjugate L (M + D) - conjugate L M - D) := by
  rw [show conjugate L (M + D) - conjugate L M - D =
      L * D - D * L - L * D * L by
    unfold conjugate
    noncomm_ring]
  have left : MinGap (h + 1) (L * D) := (hL.mul hD).mono (by omega)
  exact (left.sub (hD.mul hL)).sub ((left.mul hL).mono (by omega))

/-- Changes of an outside conjugator start one superdiagonal later.
The leading term is its commutator with the middle factor. -/
private theorem outsideRemainder {h : ℕ} {L M D : Mat n R}
    (hPos : 1 ≤ h) (hL : MinGap 1 L) (hM : MinGap 1 M) (hD : MinGap h D) :
    MinGap (h + 2) (conjugate (L + D) M - conjugate L M - (D * M - M * D)) := by
  rw [show conjugate (L + D) M - conjugate L M - (D * M - M * D) =
      -(D * M * L + L * M * D + D * M * D) by
    unfold conjugate
    noncomm_ring]
  have left : MinGap (h + 2) (D * M * L) := ((hD.mul hM).mul hL).mono (by omega)
  have right : MinGap (h + 2) (L * M * D) := ((hL.mul hM).mul hD).mono (by omega)
  have both : MinGap (h + 2) (D * M * D) := ((hD.mul hM).mul hD).mono (by omega)
  exact ((left.add right).add both).neg

private theorem deltaGap {h : ℕ} {X X' E : Mat n R}
    (hE : MinGap h E) (err : MinGap (h + 1) (X' - X - E)) : MinGap h (X' - X) := by
  rw [show X' - X = E + (X' - X - E) by noncomm_ring]
  exact hE.add (err.mono (by omega))

/-- Products of two unipotents preserve the sum of their leading changes. -/
private theorem twoFactorRemainder {h : ℕ} {A A' B B' DA DB : Mat n R}
    (hA' : MinGap 1 A') (hB : MinGap 1 B)
    (hDA : MinGap h DA) (hDB : MinGap h DB)
    (errA : MinGap (h + 1) (A' - A - DA)) (errB : MinGap (h + 1) (B' - B - DB)) :
    MinGap (h + 1) ((1 + A') * (1 + B') - (1 + A) * (1 + B) - (DA + DB)) := by
  rw [show (1 + A') * (1 + B') - (1 + A) * (1 + B) - (DA + DB) =
      ((A' - A - DA) + (B' - B - DB)) + ((A' - A) * B + A' * (B' - B)) by noncomm_ring]
  have left : MinGap (h + 1) ((A' - A) * B) := (deltaGap hDA errA).mul hB
  have right : MinGap (h + 1) (A' * (B' - B)) := (hA'.mul (deltaGap hDB errB)).mono (by omega)
  exact (errA.add errB).add (left.add right)

/-- Left multiplication by a fixed unitriangular matrix does not change the leading delta. -/
private theorem leftUnitRemainder {h : ℕ} {V X X' D : Mat n R}
    (hV : UpperUnitriangular V) (hD : MinGap h D) (err : MinGap (h + 1) (X' - X - D)) :
    MinGap (h + 1) (V * X' - V * X - D) := by
  rw [show V * X' - V * X - D = (X' - X - D) + (V - 1) * (X' - X) by noncomm_ring]
  exact err.add (((show MinGap 1 (V - 1) from hV).mul (deltaGap hD err)).mono (by omega))

/-- Odd-layer change, modulo every layer strictly above the one being rounded. -/
theorem middleUpdateLeading {h : ℕ} {V M N L Rr DM DN : Mat n R}
    (hPos : 1 ≤ h) (hV : UpperUnitriangular V)
    (hM : MinGap 1 M) (hN : MinGap 1 N) (hL : MinGap 1 L) (hR : MinGap 1 Rr)
    (hDM : MinGap h DM) (hDN : MinGap h DN) :
    MinGap (h + 1)
      (V * shearProduct (M + DM) (N + DN) L Rr - V * shearProduct M N L Rr - (DM + DN)) := by
  apply leftUnitRemainder hV (hDM.add hDN)
  unfold shearProduct
  exact twoFactorRemainder (conjugate_minGap hL (hM.add (hDM.mono hPos))) (conjugate_minGap hR hN)
    hDM hDN (middleRemainder hL hDM) (middleRemainder hR hDN)

/-- Even-layer change. The incoming outside offsets are h, and the leading
superdiagonal affected has offset h+1. -/
theorem outsideUpdateLeading {h : ℕ} {V M N L Rr DL DR : Mat n R}
    (hPos : 1 ≤ h) (hV : UpperUnitriangular V)
    (hM : MinGap 1 M) (hN : MinGap 1 N) (hL : MinGap 1 L) (hR : MinGap 1 Rr)
    (hDL : MinGap h DL) (hDR : MinGap h DR) :
    MinGap (h + 2)
      (V * shearProduct M N (L + DL) (Rr + DR) - V * shearProduct M N L Rr -
        ((DL * M - M * DL) + (DR * N - N * DR))) := by
  have left : MinGap (h + 1) (DL * M - M * DL) :=
    (hDL.mul hM).sub ((hM.mul hDL).mono (by omega))
  have right : MinGap (h + 1) (DR * N - N * DR) :=
    (hDR.mul hN).sub ((hN.mul hDR).mono (by omega))
  apply leftUnitRemainder hV (left.add right)
  unfold shearProduct
  exact twoFactorRemainder (conjugate_minGap (hL.add (hDL.mono hPos)) hM) (conjugate_minGap hR hN)
    left right (outsideRemainder hPos hL hM hDL) (outsideRemainder hPos hR hN hDR)

end Perturbation


section Layers

variable {n : ℕ} {R : Type*} [Ring R]

/-- Restrict to one exact superdiagonal, with its entries supplied row by row. -/
def bandAt (h : ℕ) (b : Fin n → R) : Mat n R :=
  fun i j => if j.val = i.val + h then b i else 0

/-- Keep only rows of the specified parity. -/
def parityRows (p : ℕ) (X : Mat n R) : Mat n R :=
  fun i j => if i.val % 2 = p then X i j else 0

theorem bandAt_exactGap (h : ℕ) (b : Fin n → R) : ExactGap h (bandAt h b) := by
  intro i j off
  simp [bandAt, off]

theorem ExactGap.restrictRows {h : ℕ} {X : Mat n R} (off : ExactGap h X) (p : ℕ) :
    ExactGap h (parityRows p X) := by
  intro i j different
  simp [parityRows, off i j different]

theorem parityRows_add (X : Mat n R) : parityRows 0 X + parityRows 1 X = X := by
  ext i j
  have two : i.val % 2 = 0 ∨ i.val % 2 = 1 := by omega
  rcases two with evenI | oddI
  · simp [parityRows, evenI]
  · simp [parityRows, oddI]

/-- An odd superdiagonal goes to the opposite parity. -/
theorem ExactGap.crossSupport_parityRows {h : ℕ} {X : Mat n R} (off : ExactGap h X)
    (oddH : h % 2 = 1) (p : ℕ) : CrossSupport p (parityRows p X) := by
  intro i j nonzero
  have rowParity : i.val % 2 = p := by
    by_contra opposite
    exact nonzero (by simp [parityRows, opposite])
  have onBand : j.val = i.val + h := by
    by_contra opposite
    exact nonzero (by simp [parityRows, off i j opposite])
  refine ⟨by omega, rowParity, ?_⟩
  have jParity : j.val % 2 = (i.val % 2 + 1) % 2 := by
    calc
      _ = (i.val + h) % 2 := congrArg (· % 2) onBand
      _ = (i.val % 2 + h % 2) % 2 := Nat.add_mod i.val h 2
      _ = _ := by rw [oddH]
  omega

theorem entry_eq_add_of_leading {h : ℕ} {X Y D : Mat n R}
    (error : MinGap (h + 1) (Y - X - D)) (i j : Fin n) (inside : j.val < i.val + (h + 1)) :
    Y i j = X i j + D i j := by
  have eq : Y i j - X i j - D i j = 0 := error i j inside
  have eq' := sub_eq_zero.mp eq
  simpa only [add_comm (D i j)] using (sub_eq_iff_eq_add.mp eq')

/-- Identify the coefficient in the even diagonal update from the actual
four commutator terms, not from an assumed scalar recurrence. -/
theorem outsideCommutator_at_nextGap {h : ℕ} {M N : Mat n R}
    (hM : CrossSupport 0 M) (hN : CrossSupport 1 N) (oddH : h % 2 = 1)
    (z : Fin n → R) (i j k l : Fin n)
    (hk : k.val = i.val + h) (hl : l.val = i.val + 1)
    (hj : j.val = i.val + h + 1) :
    ((parityRows 1 (bandAt h z) * M - M * parityRows 1 (bandAt h z)) +
      (parityRows 0 (bandAt h z) * N - N * parityRows 0 (bandAt h z))) i j =
      z i * (M + N) k j - (M + N) i l * z l := by
  have eL := (bandAt_exactGap h z).restrictRows 1
  have eR := (bandAt_exactGap h z).restrictRows 0
  have hjl : j.val = l.val + h := by omega
  have kParity : k.val % 2 = (i.val % 2 + 1) % 2 := by
    calc
      _ = (i.val + h) % 2 := congrArg (· % 2) hk
      _ = (i.val % 2 + h % 2) % 2 := Nat.add_mod i.val h 2
      _ = _ := by rw [oddH]
  have lParity : l.val % 2 = (i.val % 2 + 1) % 2 := by
    calc
      _ = (i.val + 1) % 2 := congrArg (· % 2) hl
      _ = _ := Nat.add_mod i.val 1 2
  simp only [Matrix.add_apply, Matrix.sub_apply]
  rw [mul_of_exactGap_left eL i j k hk, mul_of_exactGap_right eL i j l hjl,
    mul_of_exactGap_left eR i j k hk, mul_of_exactGap_right eR i j l hjl]
  by_cases evenI : i.val % 2 = 0
  · have oddK : k.val % 2 = 1 := by omega
    have oddL : l.val % 2 = 1 := by omega
    have Mkj : M k j = 0 := by
      by_contra nonzero
      have := (hM k j nonzero).2.1
      omega
    have Nil : N i l = 0 := by
      by_contra nonzero
      have := (hN i l nonzero).2.1
      omega
    simp [parityRows, bandAt, evenI, oddL, hk, hjl, Mkj, Nil]; abel
  · have oddI : i.val % 2 = 1 := by omega
    have evenK : k.val % 2 = 0 := by omega
    have evenL : l.val % 2 = 0 := by omega
    have Nkj : N k j = 0 := by
      by_contra nonzero
      have := (hN k j nonzero).2.1
      omega
    have Mil : M i l = 0 := by
      by_contra nonzero
      have := (hM i l nonzero).2.1
      omega
    simp [parityRows, bandAt, oddI, evenL, hk, hjl, Nkj, Mil]; abel

end Layers


section IntegralLayers

variable {n : ℕ}

def IntegerEntry (x : ℝ) : Prop := ∃ k : ℤ, x = (k : ℝ)

def IntegralAtGap (h : ℕ) (X : Mat n ℝ) : Prop :=
  ∀ i j : Fin n, j.val = i.val + h → IntegerEntry (X i j)

/-- Actual odd-superdiagonal rounding, preserving every earlier layer. -/
theorem roundOddSuperdiagonal {h : ℕ} (oddH : h % 2 = 1) {V M N L Rr : Mat n ℝ}
    (hV : UpperUnitriangular V)
    (hM : MinGap 1 M) (hN : MinGap 1 N) (hL : MinGap 1 L) (hR : MinGap 1 Rr) :
    ∃ z : Fin n → ℝ,
      (∀ i, (if h = 1 then 1 else 0) ≤ z i ∧ z i < (if h = 1 then 2 else 1)) ∧
      let X := bandAt h z
      let W' := shearProduct (M + parityRows 0 X) (N + parityRows 1 X) L Rr
      MinGap h (V * W' - V * shearProduct M N L Rr) ∧ IntegralAtGap h (V * W') := by
  let W := shearProduct M N L Rr
  have atRow : ∀ i : Fin n, ∃ t : ℝ,
      (if h = 1 then 1 else 0) ≤ t ∧ t < (if h = 1 then 2 else 1) ∧
      ∀ j : Fin n, j.val = i.val + h → IntegerEntry ((V * W) i j + t) := by
    intro i
    by_cases existsCol : i.val + h < n
    · let j₀ : Fin n := ⟨i.val + h, existsCol⟩
      obtain ⟨t, lower, upper, integral⟩ := roundOddEntry ((V * W) i j₀) (decide (h = 1))
      refine ⟨t, by simpa using lower, by simpa using upper, ?_⟩
      intro j hj
      have jEq : j = j₀ := Fin.ext hj
      simpa only [jEq, IntegerEntry] using integral
    · refine ⟨(if h = 1 then 1 else 0), le_rfl, ?_, ?_⟩
      · split <;> norm_num
      · intro j hj
        have jBound := j.isLt
        omega
  choose z lower upper integral using atRow
  refine ⟨z, fun i => ⟨lower i, upper i⟩, ?_⟩
  let X := bandAt h z
  let W' := shearProduct (M + parityRows 0 X) (N + parityRows 1 X) L Rr
  change MinGap h (V * W' - V * W) ∧ IntegralAtGap h (V * W')
  have eX := bandAt_exactGap h z
  have leading : MinGap (h + 1) (V * W' - V * W - X) := by
    have d := middleUpdateLeading (by omega : 1 ≤ h) hV hM hN hL hR
      ((eX.restrictRows 0).minGap) ((eX.restrictRows 1).minGap)
    simpa only [X, W, W', parityRows_add] using d
  refine ⟨deltaGap eX.minGap leading, ?_⟩
  intro i j hj
  rw [entry_eq_add_of_leading leading i j (by omega)]
  simpa only [X, bandAt, hj, ↓reduceIte] using integral i j hj

/-- Evaluate entries on a finite band with zero extension outside the index set. -/
def bandValue (X : Mat n ℝ) (h i : ℕ) : ℝ :=
  if bound : i + h < n then X ⟨i, by omega⟩ ⟨i + h, bound⟩ else 0

/-- Extend the adjacent pivots by one so that all recurrence denominators
outside the finite path are positive as well. -/
def firstBandValue (P : Mat n ℝ) (i : ℕ) : ℝ :=
  if bound : i + 1 < n then P ⟨i, by omega⟩ ⟨i + 1, bound⟩ else 1

private theorem bandValue_eq (X : Mat n ℝ) (h : ℕ) (i j : Fin n) (atBand : j.val = i.val + h) :
    bandValue X h i.val = X i j := by
  unfold bandValue
  split
  · congr 1
    exact Fin.ext atBand.symm
  · have := j.isLt
    omega

private theorem firstBandValue_eq (P : Mat n ℝ) (i j : Fin n) (adjacent : j.val = i.val + 1) :
    firstBandValue P i.val = P i j := by
  unfold firstBandValue
  split
  · congr 1
    exact Fin.ext adjacent.symm
  · have := j.isLt
    omega

/-- Actual even-superdiagonal rounding. The chosen entries are on the previous
odd offset of the outside conjugators. Earlier entries of V·W are unchanged. -/
theorem roundEvenSuperdiagonal {h : ℕ} (oddH : h % 2 = 1) {V M N L Rr : Mat n ℝ}
    (hV : UpperUnitriangular V)
    (hM : CrossSupport 0 M) (hN : CrossSupport 1 N)
    (hL : MinGap 1 L) (hR : MinGap 1 Rr)
    (firstPositive : ∀ i j : Fin n, j.val = i.val + 1 → 1 ≤ (M + N) i j) :
    ∃ z : Fin n → ℝ, (∀ i, 0 ≤ z i ∧ z i < 1) ∧
      let X := bandAt h z
      let W' := shearProduct M N (L + parityRows 1 X) (Rr + parityRows 0 X)
      MinGap (h + 1) (V * W' - V * shearProduct M N L Rr) ∧ IntegralAtGap (h + 1) (V * W') := by
  let W := shearProduct M N L Rr
  let p := firstBandValue (M + N)
  let c := bandValue (V * W) (h + 1)
  let q : ℕ → ℝ := fun i => p (i + h)
  let s := roundEvenPath c p q
  have pLower : ∀ i, 1 ≤ p i := by
    intro i
    change 1 ≤ firstBandValue (M + N) i
    unfold firstBandValue
    split
    · exact firstPositive _ _ rfl
    · exact le_rfl
  let z : Fin n → ℝ := fun i => s i.val
  refine ⟨z, fun i => roundEvenPath_bounds pLower i.val, ?_⟩
  let X := bandAt h z
  let DL := parityRows 1 X
  let DR := parityRows 0 X
  let C := (DL * M - M * DL) + (DR * N - N * DR)
  let W' := shearProduct M N (L + DL) (Rr + DR)
  change MinGap (h + 1) (V * W' - V * W) ∧ IntegralAtGap (h + 1) (V * W')
  have exactBand := bandAt_exactGap h z
  have dl := (exactBand.restrictRows 1).minGap
  have dr := (exactBand.restrictRows 0).minGap
  have commutatorGap : MinGap (h + 1) C :=
    ((dl.mul hM.minGap).sub ((hM.minGap.mul dl).mono (by omega))).add
      ((dr.mul hN.minGap).sub ((hN.minGap.mul dr).mono (by omega)))
  have leading : MinGap (h + 2) (V * W' - V * W - C) :=
    outsideUpdateLeading (by omega) hV hM.minGap hN.minGap hL hR dl dr
  refine ⟨deltaGap commutatorGap leading, ?_⟩
  intro i j hj
  have bound := j.isLt
  let k : Fin n := ⟨i.val + h, by omega⟩
  let l : Fin n := ⟨i.val + 1, by omega⟩
  have tailAdjacent : j.val = k.val + 1 := by dsimp [k]; omega
  have atC : c i.val = (V * W) i j := bandValue_eq _ _ _ _ hj
  have atP : p i.val = (M + N) i l := firstBandValue_eq _ _ _ rfl
  have atQ : q i.val = (M + N) k j := firstBandValue_eq _ _ _ tailAdjacent
  obtain ⟨integer, floorEq⟩ := roundEvenPath_integral pLower i.val
  refine ⟨integer, ?_⟩
  calc
    (V * W') i j = (V * W) i j + C i j := entry_eq_add_of_leading leading i j (by omega)
    _ = c i.val + q i.val * s i.val - p i.val * s (i.val + 1) := by
      have commutator := outsideCommutator_at_nextGap hM hN oddH z i j k l rfl rfl (by omega)
      change ((V * W) i j + C i j) = _
      rw [show C i j = z i * (M + N) k j - (M + N) i l * z l from commutator]
      rw [atC, atP, atQ]
      change _ + (s i.val * _ - _ * s (i.val + 1)) = _
      ring
    _ = (integer : ℝ) := floorEq

end IntegralLayers


section Construction

variable {n : ℕ}

structure ShearParameters (n : ℕ) where
  M : Mat n ℝ
  N : Mat n ℝ
  L : Mat n ℝ
  Rr : Mat n ℝ

def ShearParameters.product (s : ShearParameters n) : Mat n ℝ :=
  shearProduct s.M s.N s.L s.Rr

def ShearParameters.inverseProduct (s : ShearParameters n) : Mat n ℝ :=
  shearInverse s.M s.N s.L s.Rr

def ZeroFrom (h : ℕ) (X : Mat n ℝ) : Prop :=
  ∀ i j : Fin n, i.val + h ≤ j.val → X i j = 0

def EntryBox (upper : Fin n → Fin n → ℝ) (X : Mat n ℝ) : Prop :=
  ∀ i j, 0 ≤ X i j ∧ X i j < upper i j

def middleCeiling (i j : Fin n) : ℝ := if j.val = i.val + 1 then 2 else 1

def IntegralBefore (h : ℕ) (X : Mat n ℝ) : Prop :=
  ∀ i j : Fin n, j.val < i.val + h → IntegerEntry (X i j)

def FirstBandPositive (M N : Mat n ℝ) : Prop :=
  ∀ i j : Fin n, j.val = i.val + 1 → 1 ≤ (M + N) i j

private theorem CrossSupport.add {p : ℕ} {X Y : Mat n ℝ}
    (hX : CrossSupport p X) (hY : CrossSupport p Y) : CrossSupport p (X + Y) := by
  intro i j nonzero
  by_cases leftZero : X i j = 0
  · have rightNonzero : Y i j ≠ 0 := by simpa only [Matrix.add_apply, leftZero, zero_add] using nonzero
    exact hY i j rightNonzero
  · exact hX i j leftZero

private theorem ZeroFrom.mono {a b : ℕ} {X : Mat n ℝ}
    (h : ZeroFrom a X) (hab : a ≤ b) : ZeroFrom b X := by
  intro i j beyond
  exact h i j (by omega)

private theorem ZeroFrom.advance {h : ℕ} {X D : Mat n ℝ}
    (hX : ZeroFrom h X) (hD : ExactGap h D) : ZeroFrom (h + 1) (X + D) := by
  intro i j beyond
  rw [Matrix.add_apply, hX i j (by omega), hD i j (by omega), add_zero]

private theorem EntryBox.addOnZeroBand {h : ℕ} {upper : Fin n → Fin n → ℝ} {X D : Mat n ℝ}
    (hX : EntryBox upper X) (hD : EntryBox upper D) (empty : ZeroFrom h X) (off : ExactGap h D) :
    EntryBox upper (X + D) := by
  intro i j
  by_cases onBand : j.val = i.val + h
  · simpa only [Matrix.add_apply, empty i j (by omega), zero_add] using hD i j
  · simpa only [Matrix.add_apply, off i j onBand, add_zero] using hX i j

private theorem boxOfParityBand {upper : Fin n → Fin n → ℝ} {z : Fin n → ℝ} (h p : ℕ)
    (positive : ∀ i j, 0 < upper i j)
    (onBand : ∀ i j : Fin n, j.val = i.val + h → 0 ≤ z i ∧ z i < upper i j) :
    EntryBox upper (parityRows p (bandAt h z)) := by
  intro i j
  by_cases color : i.val % 2 = p
  · by_cases atBand : j.val = i.val + h
    · simpa [parityRows, bandAt, color, atBand] using onBand i j atBand
    · simpa [parityRows, bandAt, atBand] using And.intro (le_refl (0 : ℝ)) (positive i j)
  · simpa [parityRows, color] using And.intro (le_refl (0 : ℝ)) (positive i j)

private theorem middleCeiling_pos (i j : Fin n) : 0 < middleCeiling i j := by
  unfold middleCeiling
  split <;> norm_num

private theorem IntegralBefore.advance {h : ℕ} {X Y : Mat n ℝ}
    (earlier : IntegralBefore h X) (unchanged : MinGap h (Y - X)) (atBand : IntegralAtGap h Y) :
    IntegralBefore (h + 1) Y := by
  intro i j below
  by_cases onBand : j.val = i.val + h
  · exact atBand i j onBand
  · have before : j.val < i.val + h := by omega
    have same : Y i j - X i j = 0 := unchanged i j before
    rw [sub_eq_zero.mp same]
    exact earlier i j before

/-- All offsets below h are rounded; later parameter offsets are still zero. -/
structure Prefix (V : Mat n ℝ) (h : ℕ) where
  params : ShearParameters n
  mSupport : CrossSupport 0 params.M
  nSupport : CrossSupport 1 params.N
  lSupport : CrossSupport 1 params.L
  rSupport : CrossSupport 0 params.Rr
  mBox : EntryBox middleCeiling params.M
  nBox : EntryBox middleCeiling params.N
  lBox : EntryBox (fun _ _ => 1) params.L
  rBox : EntryBox (fun _ _ => 1) params.Rr
  mFrontier : ZeroFrom h params.M
  nFrontier : ZeroFrom h params.N
  lFrontier : ZeroFrom (h - 1) params.L
  rFrontier : ZeroFrom (h - 1) params.Rr
  seeded : 1 < h → FirstBandPositive params.M params.N
  integral : IntegralBefore h (V * params.product)

private theorem zeroSupport (p : ℕ) : CrossSupport p (0 : Mat n ℝ) := by
  intro i j impossible
  simp at impossible

private theorem zeroBox (upper : Fin n → Fin n → ℝ) (positive : ∀ i j, 0 < upper i j) :
    EntryBox upper (0 : Mat n ℝ) := by
  intro i j
  exact And.intro (by simp) (by simpa only [Matrix.zero_apply] using positive i j)

private theorem prefixStart {V : Mat n ℝ} (hV : UpperUnitriangular V) : Nonempty (Prefix V 1) := by
  have zeroCut (h : ℕ) : ZeroFrom h (0 : Mat n ℝ) := by intro i j _; simp
  have initial : (ShearParameters.mk (0 : Mat n ℝ) 0 0 0).product = 1 := by
    simp [ShearParameters.product, shearProduct, conjugate]
  refine ⟨{
    params := ⟨0, 0, 0, 0⟩
    mSupport := zeroSupport 0
    nSupport := zeroSupport 1
    lSupport := zeroSupport 1
    rSupport := zeroSupport 0
    mBox := zeroBox middleCeiling middleCeiling_pos
    nBox := zeroBox middleCeiling middleCeiling_pos
    lBox := zeroBox _ (fun _ _ => zero_lt_one)
    rBox := zeroBox _ (fun _ _ => zero_lt_one)
    mFrontier := zeroCut _
    nFrontier := zeroCut _
    lFrontier := zeroCut _
    rFrontier := zeroCut _
    seeded := fun impossible => (lt_irrefl _ impossible).elim
    integral := ?_ }⟩
  rw [initial, mul_one]
  intro i j below
  rw [(upperUnitriangular_iff_entries V).mp hV i j (by omega)]
  by_cases same : i = j
  · subst j
    exact ⟨1, by rw [Matrix.one_apply_eq, Int.cast_one]⟩
  · exact ⟨0, by rw [Matrix.one_apply_ne same, Int.cast_zero]⟩

private theorem prefixAdvance {V : Mat n ℝ} {h : ℕ} (hV : UpperUnitriangular V)
    (hPos : 1 ≤ h) (s : Prefix V h) : Nonempty (Prefix V (h + 1)) := by
  let P := s.params
  by_cases oddH : h % 2 = 1
  · obtain ⟨z, zBounds, earlier, atH⟩ :=
      roundOddSuperdiagonal oddH hV s.mSupport.minGap s.nSupport.minGap s.lSupport.minGap s.rSupport.minGap
    let X := bandAt h z
    let DM := parityRows 0 X
    let DN := parityRows 1 X
    let next : ShearParameters n := ⟨P.M + DM, P.N + DN, P.L, P.Rr⟩
    have exactX := bandAt_exactGap h z
    have dbox (p : ℕ) : EntryBox middleCeiling (parityRows p X) := by
      apply boxOfParityBand h p middleCeiling_pos
      intro i j atBand
      obtain ⟨lo, hi⟩ := zBounds i
      refine ⟨le_trans ?_ lo, ?_⟩
      · split <;> norm_num
      · have same : j.val = i.val + 1 ↔ h = 1 := by omega
        simpa only [middleCeiling, same] using hi
    refine ⟨{
      params := next
      mSupport := s.mSupport.add (exactX.crossSupport_parityRows oddH 0)
      nSupport := s.nSupport.add (exactX.crossSupport_parityRows oddH 1)
      lSupport := s.lSupport
      rSupport := s.rSupport
      mBox := s.mBox.addOnZeroBand (dbox 0) s.mFrontier (exactX.restrictRows 0)
      nBox := s.nBox.addOnZeroBand (dbox 1) s.nFrontier (exactX.restrictRows 1)
      lBox := s.lBox
      rBox := s.rBox
      mFrontier := s.mFrontier.advance (exactX.restrictRows 0)
      nFrontier := s.nFrontier.advance (exactX.restrictRows 1)
      lFrontier := s.lFrontier.mono (by omega)
      rFrontier := s.rFrontier.mono (by omega)
      seeded := ?_
      integral := s.integral.advance earlier atH }⟩
    intro _ i j adjacent
    change 1 ≤ (P.M + DM + (P.N + DN)) i j
    by_cases first : h = 1
    · have mZero : P.M i j = 0 := s.mFrontier i j (by omega)
      have nZero : P.N i j = 0 := s.nFrontier i j (by omega)
      have splitX : DM i j + DN i j = X i j := by
        exact congrFun (congrFun (parityRows_add X) i) j
      simp only [Matrix.add_apply, mZero, nZero, zero_add, splitX]
      simpa only [X, bandAt, first, adjacent, ↓reduceIte] using (zBounds i).1
    · have off : j.val ≠ i.val + h := by omega
      have dmZero : DM i j = 0 := (exactX.restrictRows 0) i j off
      have dnZero : DN i j = 0 := (exactX.restrictRows 1) i j off
      simpa only [Matrix.add_apply, dmZero, dnZero, add_zero] using s.seeded (by omega) i j adjacent
  · let d := h - 1
    have dSucc : d + 1 = h := by dsimp [d]; omega
    have oddD : d % 2 = 1 := by dsimp [d]; omega
    have seeded := s.seeded (by omega : 1 < h)
    obtain ⟨z, zBounds, earlier, atH⟩ :=
      roundEvenSuperdiagonal oddD hV s.mSupport s.nSupport s.lSupport.minGap s.rSupport.minGap seeded
    let X := bandAt d z
    let DL := parityRows 1 X
    let DR := parityRows 0 X
    let next : ShearParameters n := ⟨P.M, P.N, P.L + DL, P.Rr + DR⟩
    have exactX := bandAt_exactGap d z
    have dbox (p : ℕ) : EntryBox (fun _ _ => 1) (parityRows p X) :=
      boxOfParityBand d p (fun _ _ => zero_lt_one) (fun i _ _ => zBounds i)
    have earlier' : MinGap h (V * next.product - V * P.product) := by
      have e : MinGap (d + 1) (V * next.product - V * P.product) := earlier
      rwa [dSucc] at e
    have atH' : IntegralAtGap h (V * next.product) := by
      have e : IntegralAtGap (d + 1) (V * next.product) := atH
      rwa [dSucc] at e
    refine ⟨{
      params := next
      mSupport := s.mSupport
      nSupport := s.nSupport
      lSupport := s.lSupport.add (exactX.crossSupport_parityRows oddD 1)
      rSupport := s.rSupport.add (exactX.crossSupport_parityRows oddD 0)
      mBox := s.mBox
      nBox := s.nBox
      lBox := s.lBox.addOnZeroBand (dbox 1) s.lFrontier (exactX.restrictRows 1)
      rBox := s.rBox.addOnZeroBand (dbox 0) s.rFrontier (exactX.restrictRows 0)
      mFrontier := s.mFrontier.mono (by omega)
      nFrontier := s.nFrontier.mono (by omega)
      lFrontier := ?_
      rFrontier := ?_
      seeded := fun _ => seeded
      integral := s.integral.advance earlier' atH' }⟩
    · have hL : ZeroFrom (d + 1) next.L := s.lFrontier.advance (exactX.restrictRows 1)
      simpa only [dSucc, Nat.add_sub_cancel] using hL
    · have hR : ZeroFrom (d + 1) next.Rr := s.rFrontier.advance (exactX.restrictRows 0)
      simpa only [dSucc, Nat.add_sub_cancel] using hR

theorem prefixExists {V : Mat n ℝ} (hV : UpperUnitriangular V) (k : ℕ) :
    Nonempty (Prefix V (k + 1)) := by
  induction k with
  | zero => exact prefixStart hV
  | succ k ih =>
    obtain ⟨s⟩ := ih
    exact prefixAdvance hV (by omega) s

/-- Finish the integral-entry part of the arithmetic construction for any
given upper-unitriangular left matrix V. No entry-size bound is used here. -/
theorem integralShearProduct {V : Mat n ℝ} (hV : UpperUnitriangular V) :
    ∃ s : Prefix V (n + 1), ∀ i j : Fin n, IntegerEntry ((V * s.params.product) i j) := by
  obtain ⟨s⟩ := prefixExists hV n
  refine ⟨s, fun i j => s.integral i j ?_⟩
  have jBound := j.isLt
  omega

end Construction


section InverseAndIntegers

variable {n : ℕ}

private theorem minGap_one {R : Type*} [Ring R] : MinGap 0 (1 : Mat n R) := by
  intro i j below
  have different : i ≠ j := by
    intro same
    subst j
    omega
  exact Matrix.one_apply_ne different

private theorem MinGap.pow {R : Type*} [Ring R] {D : Mat n R} (hD : MinGap 1 D) (k : ℕ) :
    MinGap k (D ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using minGap_one
  | succ k ih =>
    rw [pow_succ]
    exact ih.mul hD

private theorem MinGap.sum {R : Type*} [Ring R] {α : Type*}
    (d : ℕ) (s : Finset α) (F : α → Mat n R) (hF : ∀ a ∈ s, MinGap d (F a)) :
    MinGap d (∑ a ∈ s, F a) := by
  intro i j below
  rw [Matrix.sum_apply]
  exact Finset.sum_eq_zero fun a ha => hF a ha i j below

/-- Finite geometric inversion of any upper-unitriangular matrix.
No division by a determinant or supplied inverse is needed. -/
theorem existsUpperUnitriangularInverse {R : Type*} [Ring R] {U : Mat n R}
    (hU : UpperUnitriangular U) :
    ∃ V : Mat n R, UpperUnitriangular V ∧ U * V = 1 ∧ V * U = 1 := by
  let D := 1 - U
  have hD : MinGap 1 D := by
    rw [show D = -(U - 1) by dsimp [D]; noncomm_ring]
    exact (show MinGap 1 (U - 1) from hU).neg
  have nilpotent : D ^ (n + 1) = 0 := by
    ext i j
    rw [(hD.pow (n + 1)) i j (by have := j.isLt; omega), Matrix.zero_apply]
  let V := ∑ k ∈ Finset.range (n + 1), D ^ k
  have sameU : 1 - D = U := by dsimp [D]; noncomm_ring
  have vUpper : UpperUnitriangular V := by
    unfold UpperUnitriangular
    have sumHigher : V - 1 = ∑ k ∈ Finset.range n, D ^ (k + 1) := by
      rw [show V = (∑ k ∈ Finset.range n, D ^ (k + 1)) + D ^ 0 from Finset.sum_range_succ' _ _]
      simp
    rw [sumHigher]
    exact MinGap.sum 1 _ _ fun k _ => (hD.pow (k + 1)).mono (by omega)
  have left : (1 - D) * V = 1 - D ^ (n + 1) := mul_neg_geom_sum D (n + 1)
  have right : V * (1 - D) = 1 - D ^ (n + 1) := geom_sum_mul_neg D (n + 1)
  rw [sameU, nilpotent, sub_zero] at left right
  exact ⟨V, vUpper, left, right⟩

private theorem upperUnitriangularIntegerDet {Z : Mat n ℤ} (upper : UpperUnitriangular Z) :
    Z.det = 1 := by
  have triangular : Z.IsUpperTriangular := by
    intro i j below
    have value := (upperUnitriangular_iff_entries Z).mp upper i j below.le
    simpa [show i ≠ j from below.ne'] using value
  rw [Matrix.det_of_isUpperTriangular triangular]
  refine Finset.prod_eq_one fun i _ => ?_
  simpa using (upperUnitriangular_iff_entries Z).mp upper i i le_rfl

/-- Turn integral entries of a real upper-unitriangular matrix into an actual
integer matrix of determinant one without changing any entry. -/
theorem integerMatrixOfIntegralUpper {X : Mat n ℝ} (upper : UpperUnitriangular X)
    (integral : ∀ i j : Fin n, IntegerEntry (X i j)) :
    ∃ Z : Mat n ℤ, UpperUnitriangular Z ∧ Z.det = 1 ∧ Z.map ((↑) : ℤ → ℝ) = X := by
  choose z hz using integral
  let Z : Mat n ℤ := z
  have asReal : Z.map ((↑) : ℤ → ℝ) = X := by
    ext i j
    exact (hz i j).symm
  have upperZ : UpperUnitriangular Z := by
    refine (upperUnitriangular_iff_entries Z).2 fun i j below => ?_
    have realEntry : X i j = (1 : Mat n ℝ) i j :=
      (upperUnitriangular_iff_entries X).mp upper i j below
    by_cases same : i = j
    · subst j
      have value : (Z i i : ℝ) = 1 := by
        rw [show (Z i i : ℝ) = X i i from (hz i i).symm, realEntry, Matrix.one_apply_eq]
      rw [Matrix.one_apply_eq]
      exact_mod_cast value
    · have value : (Z i j : ℝ) = 0 := by
        rw [show (Z i j : ℝ) = X i j from (hz i j).symm, realEntry, Matrix.one_apply_ne same]
      rw [Matrix.one_apply_ne same]
      exact_mod_cast value
  exact ⟨Z, upperZ, upperUnitriangularIntegerDet upperZ, asReal⟩

/-- The arithmetic integer multiplier, before the quantitative product estimate. -/
theorem constructIntegralRightShear {U : Mat n ℝ} (hU : UpperUnitriangular U) :
    ∃ V : Mat n ℝ, U * V = 1 ∧
      ∃ s : Prefix V (n + 1), ∃ Z : Mat n ℤ, UpperUnitriangular Z ∧ Z.det = 1 ∧
        U * Z.map ((↑) : ℤ → ℝ) = s.params.product := by
  obtain ⟨V, vUpper, uv, _⟩ := existsUpperUnitriangularInverse hU
  obtain ⟨s, integral⟩ := integralShearProduct vUpper
  have wUpper : UpperUnitriangular s.params.product :=
    (interleavedSquareZeroFactors s.mSupport s.nSupport s.lSupport s.rSupport).2.2.1
  obtain ⟨Z, upperZ, detZ, entries⟩ := integerMatrixOfIntegralUpper (vUpper.mul wUpper) integral
  refine ⟨V, uv, s, Z, upperZ, detZ, ?_⟩
  rw [entries, ← Matrix.mul_assoc, uv, one_mul]

end InverseAndIntegers


section EntryBounds

variable {n : ℕ}

def EntryAbsBound (X : Mat n ℝ) (c : ℝ) : Prop := ∀ i j, |X i j| ≤ c

private theorem EntryAbsBound.mul {X Y : Mat n ℝ} {a b : ℝ}
    (hX : EntryAbsBound X a) (hY : EntryAbsBound Y b) (ha : 0 ≤ a) :
    EntryAbsBound (X * Y) ((n : ℝ) * a * b) := by
  intro i j
  rw [Matrix.mul_apply]
  calc
    _ ≤ ∑ k : Fin n, |X i k * Y k j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin n, a * b := Finset.sum_le_sum fun k _ => by
      rw [abs_mul]
      exact mul_le_mul (hX i k) (hY k j) (abs_nonneg _) ha
    _ = _ := by simp [mul_assoc]

/-- Count a weakly ordered internal pair by pairing its transpose, with the
diagonal counted twice. This suffices instead of the sharper full path count. -/
private theorem orderedPairWeight (n : ℕ) (w : ℝ) :
    (∑ l : Fin n, ∑ k : Fin n, if k ≤ l then w else 0) = (n : ℝ) * ((n : ℝ) + 1) / 2 * w := by
  let S : ℝ := ∑ l : Fin n, ∑ k : Fin n, if k ≤ l then w else 0
  have flipped : (∑ l : Fin n, ∑ k : Fin n, if l ≤ k then w else 0) = S := by
    dsimp [S]
    rw [Finset.sum_comm]
  have eachPair (k l : Fin n) :
      (if k ≤ l then w else 0) + (if l ≤ k then w else 0) = w + (if k = l then w else 0) := by
    rcases lt_trichotomy k l with less | same | greater
    · simp [less.le, not_le_of_gt less, less.ne]
    · simp [same]
    · simp [greater.le, not_le_of_gt greater, greater.ne']
  have twice : S + S = (n : ℝ) * ((n : ℝ) + 1) * w := by
    calc
      S + S = ∑ l : Fin n, ∑ k : Fin n, ((if k ≤ l then w else 0) + (if l ≤ k then w else 0)) := by
        simp only [Finset.sum_add_distrib]
        exact congrArg (S + ·) flipped.symm
      _ = ∑ l : Fin n, ∑ k : Fin n, (w + (if k = l then w else 0)) := by
        exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => eachPair k l
      _ = _ := by
        simp [Finset.sum_add_distrib, Finset.sum_ite_eq', Fintype.card_fin, nsmul_eq_mul]
        ring
  change S = _
  linear_combination twice / 2

/-- Only the middle factor needs to be upper triangular for this estimate. -/
private theorem threeFactorBound {X Y Z : Mat n ℝ} {a b c : ℝ}
    (hX : EntryAbsBound X a) (hY : EntryAbsBound Y b) (hZ : EntryAbsBound Z c)
    (upperY : MinGap 0 Y) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    EntryAbsBound (X * Y * Z) ((n : ℝ) * ((n : ℝ) + 1) / 2 * (a * b * c)) := by
  intro i j
  rw [show (X * Y * Z) i j = ∑ l : Fin n, ∑ k : Fin n, X i k * Y k l * Z l j by
    simp only [Matrix.mul_apply, Finset.sum_mul]]
  calc
    _ ≤ ∑ l : Fin n, |∑ k : Fin n, X i k * Y k l * Z l j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ l : Fin n, ∑ k : Fin n, |X i k * Y k l * Z l j| :=
      Finset.sum_le_sum fun l _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ l : Fin n, ∑ k : Fin n, if k ≤ l then a * b * c else 0 := by
      refine Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun k _ => ?_
      by_cases good : k ≤ l
      · rw [ite_eq_left good, abs_mul, abs_mul]
        exact mul_le_mul (mul_le_mul (hX i k) (hY k l) (abs_nonneg _) ha) (hZ l j)
          (abs_nonneg _) (mul_nonneg ha hb)
      · have tooLow : l.val < k.val + 0 := by omega
        rw [ite_eq_right good, upperY k l tooLow, mul_zero, zero_mul, abs_zero]
    _ = _ := orderedPairWeight n (a * b * c)

/-- A sufficient six-factor bound with just one upper-triangular internal pair retained. -/
private theorem sixFactorBound {A B C D E F : Mat n ℝ}
    (hA : EntryAbsBound A 1) (hB : EntryAbsBound B 2) (hC : EntryAbsBound C 1)
    (hD : EntryAbsBound D 1) (hE : EntryAbsBound E 2) (hF : EntryAbsBound F 1)
    (upperB : MinGap 0 B) :
    EntryAbsBound (A * B * C * (D * E * F)) (2 * ((n : ℝ) + 1) ^ 5) := by
  have abc : EntryAbsBound (A * B * C) ((n : ℝ) * ((n : ℝ) + 1)) := by
    have abc' := threeFactorBound hA hB hC upperB (by norm_num) (by norm_num)
    rwa [show (n : ℝ) * ((n : ℝ) + 1) / 2 * (1 * 2 * 1) =
      (n : ℝ) * ((n : ℝ) + 1) by ring] at abc'
  have abcd := abc.mul hD (by positivity)
  have abcde := abcd.mul hE (by positivity)
  have abcdef := abcde.mul hF (by positivity)
  intro i j
  calc
    _ = |(A * B * C * D * E * F) i j| := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
    _ ≤ _ := abcdef i j
    _ = 2 * (n : ℝ) ^ 4 * ((n : ℝ) + 1) := by ring
    _ ≤ _ := by
      have powers : (n : ℝ) ^ 4 ≤ ((n : ℝ) + 1) ^ 4 :=
        pow_le_pow_left₀ (Nat.cast_nonneg n) (by linarith) 4
      rw [show (2 : ℝ) * ((n : ℝ) + 1) ^ 5 = 2 * ((n : ℝ) + 1) ^ 4 * ((n : ℝ) + 1) by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left powers (by norm_num)) (by positivity)

private theorem absBoundOfMiddleBox {X : Mat n ℝ} (box : EntryBox middleCeiling X) :
    EntryAbsBound X 2 := by
  intro i j
  rw [abs_of_nonneg (box i j).1]
  apply (box i j).2.le.trans
  unfold middleCeiling
  split <;> norm_num

private theorem absBoundOfOutsideBox {X : Mat n ℝ} (box : EntryBox (fun _ _ => 1) X) :
    EntryAbsBound X 1 := by
  intro i j
  rw [abs_of_nonneg (box i j).1]
  exact (box i j).2.le

private theorem EntryAbsBound.onePlus {X : Mat n ℝ} {c : ℝ}
    (box : EntryAbsBound X c) (strictUpper : MinGap 1 X) (cLarge : 1 ≤ c) :
    EntryAbsBound (1 + X) c := by
  intro i j
  rw [Matrix.add_apply]
  by_cases same : i = j
  · subst j
    rw [Matrix.one_apply_eq, strictUpper i i (by omega), add_zero, abs_one]
    exact cLarge
  · rw [Matrix.one_apply_ne same, zero_add]
    exact box i j

private theorem EntryAbsBound.oneMinus {X : Mat n ℝ} {c : ℝ}
    (box : EntryAbsBound X c) (strictUpper : MinGap 1 X) (cLarge : 1 ≤ c) :
    EntryAbsBound (1 - X) c := by
  have negBox : EntryAbsBound (-X) c := by
    intro i j
    simpa only [Matrix.neg_apply, abs_neg] using box i j
  rw [sub_eq_add_neg]
  exact negBox.onePlus strictUpper.neg cLarge

theorem shearProductsEntryBound {V : Mat n ℝ} {h : ℕ} (s : Prefix V h) :
    EntryAbsBound s.params.product (2 * ((n : ℝ) + 1) ^ 5) ∧
      EntryAbsBound s.params.inverseProduct (2 * ((n : ℝ) + 1) ^ 5) := by
  have hM := absBoundOfMiddleBox s.mBox
  have hN := absBoundOfMiddleBox s.nBox
  have hL := absBoundOfOutsideBox s.lBox
  have hR := absBoundOfOutsideBox s.rBox
  have mUpper : MinGap 0 s.params.M := s.mSupport.minGap.mono (by decide)
  have nUpper : MinGap 0 s.params.N := s.nSupport.minGap.mono (by decide)
  constructor
  · rw [ShearParameters.product, shearProduct_sixFactors s.lSupport.squareZero s.rSupport.squareZero]
    exact sixFactorBound (hL.onePlus s.lSupport.minGap le_rfl) (hM.onePlus s.mSupport.minGap (by norm_num))
      (hL.oneMinus s.lSupport.minGap le_rfl) (hR.onePlus s.rSupport.minGap le_rfl)
      (hN.onePlus s.nSupport.minGap (by norm_num)) (hR.oneMinus s.rSupport.minGap le_rfl)
      (minGap_one.add mUpper)
  · rw [ShearParameters.inverseProduct, shearInverse_sixFactors s.lSupport.squareZero s.rSupport.squareZero]
    exact sixFactorBound (hR.onePlus s.rSupport.minGap le_rfl) (hN.oneMinus s.nSupport.minGap (by norm_num))
      (hR.oneMinus s.rSupport.minGap le_rfl) (hL.onePlus s.lSupport.minGap le_rfl)
      (hM.oneMinus s.mSupport.minGap (by norm_num)) (hL.oneMinus s.lSupport.minGap le_rfl)
      (minGap_one.sub nUpper)

/-- SHEARS.md: a real upper-unitriangular input admits an integer upper-unitriangular
right multiplier with determinant one. The resulting product and its explicit two-sided
inverse have every entry bounded by 2(n+1)^5. No lattice, flag, or bit-complexity claim. -/
theorem integerShearConditioning (U : Mat n ℝ) (hU : UpperUnitriangular U) :
    ∃ (Z : Mat n ℤ) (A B : Mat n ℝ), UpperUnitriangular Z ∧ Z.det = 1 ∧ A * A = 0 ∧ B * B = 0 ∧
      let W := (1 + A) * (1 + B)
      let WInv := (1 - B) * (1 - A)
      U * Z.map ((↑) : ℤ → ℝ) = W ∧
        UpperUnitriangular W ∧ UpperUnitriangular WInv ∧
        W * WInv = 1 ∧ WInv * W = 1 ∧
        EntryAbsBound W (2 * ((n : ℝ) + 1) ^ 5) ∧ EntryAbsBound WInv (2 * ((n : ℝ) + 1) ^ 5) := by
  obtain ⟨V, _, s, Z, zUpper, zDet, zProduct⟩ := constructIntegralRightShear hU
  obtain ⟨aSquare, bSquare, wUpper, invUpper, invRight, invLeft⟩ :=
    interleavedSquareZeroFactors s.mSupport s.nSupport s.lSupport s.rSupport
  obtain ⟨wBound, invBound⟩ := shearProductsEntryBound s
  exact ⟨Z, conjugate s.params.L s.params.M, conjugate s.params.Rr s.params.N,
    zUpper, zDet, aSquare, bSquare, zProduct, wUpper, invUpper, invRight, invLeft, wBound, invBound⟩

end EntryBounds

end KiwiLean.R189
