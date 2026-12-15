module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# R549: coefficientwise algebra for the residual envelope

This file is graph-independent and uses exact rational coefficients.
The pointwise order on evaluations of a polynomial is not used.
-/

namespace KiwiLean.R549

open Polynomial

noncomputable section

abbrev RatPoly := Polynomial ℚ

/-- Coefficientwise comparison, not comparison at each positive fugacity. -/
def CoeffLE (p q : RatPoly) : Prop :=
  ∀ t : ℕ, p.coeff t ≤ q.coeff t

/-- All coefficients of a polynomial are nonnegative. -/
def CoeffNonneg (p : RatPoly) : Prop :=
  ∀ t : ℕ, 0 ≤ p.coeff t

theorem CoeffLE.refl (p : RatPoly) : CoeffLE p p := fun _ => le_rfl

theorem CoeffLE.refl_of_eq {p q : RatPoly} (h : p = q) : CoeffLE p q := h ▸ CoeffLE.refl p

theorem CoeffLE.trans {p q r : RatPoly} (hpq : CoeffLE p q) (hqr : CoeffLE q r) :
    CoeffLE p r := fun t => (hpq t).trans (hqr t)

theorem coeffLE_iff_sub_nonneg {p q : RatPoly} :
    CoeffLE p q ↔ CoeffNonneg (q - p) := by
  simp only [CoeffLE, CoeffNonneg, coeff_sub, sub_nonneg]

theorem CoeffNonneg.add {p q : RatPoly} (hp : CoeffNonneg p) (hq : CoeffNonneg q) :
    CoeffNonneg (p + q) := by
  intro t
  rw [coeff_add]
  exact add_nonneg (hp t) (hq t)

theorem CoeffNonneg.mul {p q : RatPoly} (hp : CoeffNonneg p) (hq : CoeffNonneg q) :
    CoeffNonneg (p * q) := by
  intro t
  rw [coeff_mul]
  exact Finset.sum_nonneg fun ij _ => mul_nonneg (hp ij.1) (hq ij.2)

theorem coeffNonneg_one : CoeffNonneg (1 : RatPoly) := by
  intro t
  by_cases ht : t = 0 <;> simp [Polynomial.coeff_one, ht]

theorem coeffNonneg_X : CoeffNonneg (X : RatPoly) := by
  intro t
  by_cases ht : 1 = t <;> simp [Polynomial.coeff_X, ht]

theorem CoeffNonneg.pow {p : RatPoly} (hp : CoeffNonneg p) (n : ℕ) : CoeffNonneg (p ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using coeffNonneg_one
  | succ n ih =>
    rw [pow_succ]
    exact ih.mul hp

theorem CoeffNonneg.smul {p : RatPoly} (hp : CoeffNonneg p) {c : ℚ} (hc : 0 ≤ c) :
    CoeffNonneg (c • p) := by
  intro t
  rw [coeff_smul, smul_eq_mul]
  exact mul_nonneg hc (hp t)

theorem CoeffLE.add {p q r s : RatPoly} (hpq : CoeffLE p q) (hrs : CoeffLE r s) :
    CoeffLE (p + r) (q + s) := by
  intro t
  simpa only [coeff_add] using add_le_add (hpq t) (hrs t)

theorem CoeffLE.smul {p q : RatPoly} (hpq : CoeffLE p q) {c : ℚ} (hc : 0 ≤ c) :
    CoeffLE (c • p) (c • q) := by
  intro t
  simpa only [coeff_smul, smul_eq_mul] using mul_le_mul_of_nonneg_left (hpq t) hc

theorem CoeffNonneg.smul_mono {p : RatPoly} (hp : CoeffNonneg p) {c e : ℚ} (h : c ≤ e) :
    CoeffLE (c • p) (e • p) := by
  intro t
  simpa only [coeff_smul, smul_eq_mul] using mul_le_mul_of_nonneg_right h (hp t)

/-- Recover coefficientwise comparison from its derivative and constant coefficient. -/
theorem coeffLE_of_derivative {p q : RatPoly} (h0 : p.coeff 0 ≤ q.coeff 0)
    (hDerivative : CoeffLE p.derivative q.derivative) : CoeffLE p q := by
  intro t
  cases t with
  | zero => exact h0
  | succ t =>
    have h := hDerivative t
    rw [coeff_derivative, coeff_derivative] at h
    exact le_of_mul_le_mul_right h (by positivity)

def u : RatPoly := 1 + X

def increment (d : ℕ) : RatPoly := u ^ d - 1

def block (d : ℕ) : RatPoly := 2 * u ^ d - 1

def lattice (d m j : ℕ) : RatPoly := u ^ (m - j * d) * block d ^ j

def jump (d m j : ℕ) : RatPoly := lattice d m j - lattice d m (j - 1)

theorem u_coeffNonneg : CoeffNonneg u := coeffNonneg_one.add coeffNonneg_X

theorem coeff_u_pow (n t : ℕ) : (u ^ n).coeff t = (n.choose t : ℚ) := by
  rw [u, add_comm]
  exact coeff_X_add_one_pow ℚ n t

theorem increment_coeffNonneg (d : ℕ) : CoeffNonneg (increment d) := by
  intro t
  rw [increment, coeff_sub]
  by_cases ht : t = 0
  · subst t
    simp [coeff_u_pow]
  · rw [Polynomial.coeff_one, ite_eq_right ht, sub_zero, coeff_u_pow]
    positivity

theorem block_eq_pow_add_increment (d : ℕ) : block d = u ^ d + increment d := by
  unfold block increment
  ring

theorem block_coeffNonneg (d : ℕ) : CoeffNonneg (block d) := by
  rw [block_eq_pow_add_increment]
  exact (u_coeffNonneg.pow d).add (increment_coeffNonneg d)

theorem lattice_coeffNonneg (d m j : ℕ) : CoeffNonneg (lattice d m j) :=
  (u_coeffNonneg.pow _).mul ((block_coeffNonneg d).pow _)

@[simp] theorem lattice_zero (d m : ℕ) : lattice d m 0 = u ^ m := by
  simp [lattice]

@[simp] theorem jump_zero (d m : ℕ) : jump d m 0 = 0 := by
  simp [jump]

theorem jump_succ_factor {d m j : ℕ} (hj : (j + 1) * d ≤ m) :
    jump d m (j + 1) = u ^ (m - (j + 1) * d) * block d ^ j * increment d := by
  have hexp : m - j * d = (m - (j + 1) * d) + d := by
    rw [Nat.add_mul, Nat.one_mul] at hj ⊢
    omega
  rw [jump, Nat.add_sub_cancel, lattice, lattice, hexp, pow_add, pow_succ]
  rw [block_eq_pow_add_increment d]
  ring

theorem jump_coeffNonneg {d m j : ℕ} (hj : j * d ≤ m) : CoeffNonneg (jump d m j) := by
  cases j with
  | zero => simp [CoeffNonneg]
  | succ j =>
    rw [jump_succ_factor hj]
    exact ((u_coeffNonneg.pow _).mul ((block_coeffNonneg d).pow _)).mul (increment_coeffNonneg d)

/-- The next jump minus the previous jump is a nonnegative product. -/
theorem next_jump_sub {d m j : ℕ} (hj : (j + 2) * d ≤ m) :
    jump d m (j + 2) - jump d m (j + 1) =
      u ^ (m - (j + 2) * d) * block d ^ j * increment d ^ 2 := by
  have hprev : (j + 1) * d ≤ m :=
    (Nat.mul_le_mul_right d (by omega : j + 1 ≤ j + 2)).trans hj
  have hexp : m - (j + 1) * d = (m - (j + 2) * d) + d := by
    rw [show (j + 2) * d = (j + 1) * d + d by ring] at hj ⊢
    omega
  rw [jump_succ_factor (j := j + 1) hj, jump_succ_factor hprev, hexp, pow_add, pow_succ]
  rw [block_eq_pow_add_increment d]
  ring

/-- Twice the previous jump minus the next jump is a nonnegative product. -/
theorem twice_jump_sub_next {d m j : ℕ} (hj : (j + 2) * d ≤ m) :
    (2 : ℚ) • jump d m (j + 1) - jump d m (j + 2) =
      u ^ (m - (j + 2) * d) * block d ^ j * increment d := by
  have hprev : (j + 1) * d ≤ m :=
    (Nat.mul_le_mul_right d (by omega : j + 1 ≤ j + 2)).trans hj
  have hexp : m - (j + 1) * d = (m - (j + 2) * d) + d := by
    rw [show (j + 2) * d = (j + 1) * d + d by ring] at hj ⊢
    omega
  rw [jump_succ_factor (j := j + 1) hj, jump_succ_factor hprev, hexp, pow_add, pow_succ]
  rw [smul_eq_C_mul, block, increment]
  simp only [map_ofNat]
  ring

theorem jump_le_next {d m j : ℕ} (hj : (j + 2) * d ≤ m) :
    CoeffLE (jump d m (j + 1)) (jump d m (j + 2)) := by
  rw [coeffLE_iff_sub_nonneg, next_jump_sub hj]
  exact ((u_coeffNonneg.pow _).mul ((block_coeffNonneg d).pow _)).mul ((increment_coeffNonneg d).pow 2)

theorem next_jump_le_twice {d m j : ℕ} (hj : (j + 2) * d ≤ m) :
    CoeffLE (jump d m (j + 2)) ((2 : ℚ) • jump d m (j + 1)) := by
  rw [coeffLE_iff_sub_nonneg, twice_jump_sub_next hj]
  exact ((u_coeffNonneg.pow _).mul ((block_coeffNonneg d).pow _)).mul (increment_coeffNonneg d)

theorem lattice_sub_twice_jump {d m j : ℕ} (hj : (j + 1) * d ≤ m) :
    lattice d m (j + 1) - (2 : ℚ) • jump d m (j + 1) =
      u ^ (m - (j + 1) * d) * block d ^ j := by
  rw [jump_succ_factor hj, lattice, pow_succ, smul_eq_C_mul, block, increment]
  simp only [map_ofNat]
  ring

theorem twice_jump_le_lattice {d m j : ℕ} (hj : (j + 1) * d ≤ m) :
    CoeffLE ((2 : ℚ) • jump d m (j + 1)) (lattice d m (j + 1)) := by
  rw [coeffLE_iff_sub_nonneg, lattice_sub_twice_jump hj]
  exact (u_coeffNonneg.pow _).mul ((block_coeffNonneg d).pow _)

theorem lattice_coeff_zero (d m j : ℕ) : (lattice d m j).coeff 0 = 1 := by
  change constantCoeff (lattice d m j) = 1
  have h_u : constantCoeff u = 1 := by simp [u]
  have h_block : constantCoeff (block d) = 1 := by
    simp only [block, map_sub, map_mul, map_pow, h_u, one_pow, map_one, map_ofNat, mul_one]
    norm_num
  simp only [lattice, map_mul, map_pow, h_u, h_block, one_pow, mul_one]

theorem jump_coeff_zero (d m j : ℕ) : (jump d m j).coeff 0 = 0 := by
  rw [jump, coeff_sub, lattice_coeff_zero, lattice_coeff_zero, sub_self]

/-- First-interval calculation from the manuscript; the two child values
are on one line, including the negative extension. -/
theorem first_branch {d m x : ℚ} {A T : RatPoly}
    (hx : 0 ≤ x) (hxd : x ≤ d) (hT : CoeffNonneg T) :
    CoeffLE ((m - x) • (A + x • T) + (2 * x) • (A + (x - d) • T))
      (m • A + x • (A + (m - d) • T)) := by
  rw [coeffLE_iff_sub_nonneg]
  have delta :
      m • A + x • (A + (m - d) • T) -
        ((m - x) • (A + x • T) + (2 * x) • (A + (x - d) • T)) = (x * (d - x)) • T := by
    module
  rw [delta]
  exact hT.smul (mul_nonneg hx (sub_nonneg.mpr hxd))

/-- Full-interval calculation; at the rollover the child slope may be exactly twice its jump. -/
theorem full_branch {d j b y : ℚ} {A C T : RatPoly}
    (hd : 0 < d) (hy : 0 ≤ y) (hyd : y ≤ d)
    (hT : CoeffLE T ((2 / d) • (A - C))) :
    CoeffLE ((b - y) • (A + y • T) + (2 * (j * d + y)) • (C + (y / d) • (A - C)))
      (b • A + (2 * j * d) • C + y • (A + (2 * j) • (A - C) + (b - d) • T)) := by
  rw [coeffLE_iff_sub_nonneg]
  have delta :
      b • A + (2 * j * d) • C + y • (A + (2 * j) • (A - C) + (b - d) • T) -
        ((b - y) • (A + y • T) + (2 * (j * d + y)) • (C + (y / d) • (A - C))) =
      (y * (d - y)) • ((2 / d) • (A - C) - T) := by
    match_scalars <;> field_simp [hd.ne'] <;> ring
  rw [delta]
  exact (coeffLE_iff_sub_nonneg.mp hT).smul (mul_nonneg hy (sub_nonneg.mpr hyd))

/-- Short-interval calculation. L is the previous child jump (irrelevant when j = 1). -/
theorem short_branch {d j b y : ℚ} {A C L : RatPoly}
    (hd : 0 < d) (hj : 1 ≤ j) (hy : 0 ≤ y)
    (hprevious : CoeffLE (A - C) ((2 : ℚ) • L)) (hslack : CoeffLE ((2 : ℚ) • (A - C)) A) :
    CoeffLE
      ((b - y) • (A + (2 * y / d) • (A - C)) +
        (2 * (j * d + y)) • (C + (y / d) • (A - C)))
      (b • A + (2 * j * d) • C +
        y • ((2 * b / d) • (A - C) + (4 * (j - 1)) • L + (2 : ℚ) • C)) := by
  rw [coeffLE_iff_sub_nonneg]
  have delta :
      b • A + (2 * j * d) • C +
          y • ((2 * b / d) • (A - C) + (4 * (j - 1)) • L + (2 : ℚ) • C) -
        ((b - y) • (A + (2 * y / d) • (A - C)) +
          (2 * (j * d + y)) • (C + (y / d) • (A - C))) =
      y • ((A - (2 : ℚ) • (A - C)) + (2 * (j - 1)) • ((2 : ℚ) • L - (A - C))) := by
    match_scalars <;> field_simp [hd.ne'] <;> ring
  rw [delta]
  have h1 : CoeffNonneg (A - (2 : ℚ) • (A - C)) := coeffLE_iff_sub_nonneg.mp hslack
  have h2 : CoeffNonneg ((2 : ℚ) • L - (A - C)) := coeffLE_iff_sub_nonneg.mp hprevious
  exact (h1.add (h2.smul (mul_nonneg (by norm_num) (sub_nonneg.mpr hj)))).smul hy

/-- First short interval with j = 1; there is no previous-jump premise. -/
theorem short_branch_one {d b y : ℚ} {A C : RatPoly}
    (hd : 0 < d) (hy : 0 ≤ y) (hslack : CoeffLE ((2 : ℚ) • (A - C)) A) :
    CoeffLE
      ((b - y) • (A + (2 * y / d) • (A - C)) + (2 * (d + y)) • (C + (y / d) • (A - C)))
      (b • A + (2 * d) • C + y • ((2 * b / d) • (A - C) + (2 : ℚ) • C)) := by
  rw [coeffLE_iff_sub_nonneg]
  have delta :
      b • A + (2 * d) • C + y • ((2 * b / d) • (A - C) + (2 : ℚ) • C) -
        ((b - y) • (A + (2 * y / d) • (A - C)) + (2 * (d + y)) • (C + (y / d) • (A - C))) =
      y • (A - (2 : ℚ) • (A - C)) := by
    match_scalars <;> field_simp [hd.ne'] <;> ring
  rw [delta]
  exact (coeffLE_iff_sub_nonneg.mp hslack).smul hy

theorem derivative_u_pow (n : ℕ) :
    derivative (u ^ n) = (n : ℚ) • u ^ (n - 1) := by
  rw [derivative_pow, show derivative u = 1 by simp [u], mul_one, smul_eq_C_mul]

theorem derivative_increment (d : ℕ) :
    derivative (increment d) = (d : ℚ) • u ^ (d - 1) := by
  simp [increment, derivative_u_pow]

theorem derivative_block (d : ℕ) :
    derivative (block d) = (2 * (d : ℚ)) • u ^ (d - 1) := by
  have hb : block d = (2 : ℚ) • u ^ d - 1 := by rw [block, smul_eq_C_mul, map_ofNat]
  simp only [hb, derivative_sub, derivative_smul, derivative_u_pow, derivative_one, sub_zero, smul_smul]

theorem derivative_block_pow (d j : ℕ) :
    derivative (block d ^ j) = (2 * (j : ℚ) * d) • (u ^ (d - 1) * block d ^ (j - 1)) := by
  simp only [derivative_pow, derivative_block, smul_eq_C_mul, map_mul, map_ofNat]
  ring

theorem derivative_lattice_product (d a j : ℕ) :
    derivative (u ^ a * block d ^ j) =
      (a : ℚ) • (u ^ (a - 1) * block d ^ j) +
      (2 * (j : ℚ) * d) • (u ^ (a + (d - 1)) * block d ^ (j - 1)) := by
  simp only [derivative_mul, derivative_u_pow, derivative_block_pow, smul_eq_C_mul, pow_add]
  ring

/-- The normalized product giving the slope of a full parent interval. -/
def normalizedSlope (d a j : ℕ) : RatPoly :=
  (1 / (d : ℚ)) • (u ^ a * block d ^ j * increment d)

/-- Differentiate the three factors separately; the boundary case a = 0
has zero contribution from the first factor. -/
theorem derivative_normalizedSlope {d : ℕ} (hd : 0 < d) (a j : ℕ) :
    derivative (normalizedSlope d a j) =
      (a : ℚ) • normalizedSlope d (a - 1) j +
      (2 * (j : ℚ)) • (u ^ (a + (d - 1)) * block d ^ (j - 1) * increment d) +
      u ^ (a + (d - 1)) * block d ^ j := by
  have hdq : 0 < (d : ℚ) := by exact_mod_cast hd
  calc
    _ = (1 / (d : ℚ)) •
        ((a : ℚ) • (u ^ (a - 1) * block d ^ j * increment d) +
          (2 * (j : ℚ) * d) • (u ^ (a + (d - 1)) * block d ^ (j - 1) * increment d) +
          (d : ℚ) • (u ^ (a + (d - 1)) * block d ^ j)) := by
      rw [normalizedSlope, derivative_smul]
      simp only [derivative_mul, derivative_u_pow, derivative_block_pow, derivative_increment,
        smul_eq_C_mul, pow_add]
      ring
    _ = _ := by
      unfold normalizedSlope
      match_scalars <;> field_simp [hdq.ne']

end

end KiwiLean.R549
