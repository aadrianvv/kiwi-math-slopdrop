module

public import KiwiLean.R549.EnvelopeAlgebra
public import Mathlib.Tactic.Abel

@[expose] public section

/-!
# R549: a rational hinge representation of the interpolation envelope

Each slope change is a nonnegative coefficientwise jump. The last hinge
raises the slope from the last full-interval slope to twice that slope.
The resulting function agrees with the manuscript's interpolation, and
its chord and monotonicity laws do not need a graph.
-/

namespace KiwiLean.R549

open Polynomial

noncomputable section

/-- A shifted positive-part function. -/
def hinge (k x : ℚ) : ℚ := max (x - k) 0

/-- Start with the first line and add the indicated number of ordinary slope changes. -/
def regularEnvelope (d m : ℕ) : ℕ → ℚ → RatPoly
  | 0, x => lattice d m 0 + (x / (d : ℚ)) • jump d m 1
  | k + 1, x => regularEnvelope d m k x +
    (hinge (((k + 1 : ℕ) : ℚ) * d) x / (d : ℚ)) • (jump d m (k + 2) - jump d m (k + 1))

/-- The extension is convex on the entire rational line, but only
the range from minus d to m is used by the residual argument. -/
def interpolationEnvelope (d m : ℕ) (x : ℚ) : RatPoly :=
  let j := m / d
  regularEnvelope d m (j - 1) x +
    (hinge ((j : ℚ) * d) x / (d : ℚ)) • jump d m j

/-- The residual state parameter is an integer; using rationals for the chords is exact. -/
def envelope (d m : ℕ) (x : ℤ) : RatPoly := interpolationEnvelope d m (x : ℚ)

def CoeffConvex (f : ℚ → RatPoly) : Prop :=
  ∀ a b w : ℚ, 0 ≤ w → w ≤ 1 →
    CoeffLE (f ((1 - w) * a + w * b)) ((1 - w) • f a + w • f b)

def CoeffMonotone (f : ℚ → RatPoly) : Prop :=
  ∀ ⦃a b : ℚ⦄, a ≤ b → CoeffLE (f a) (f b)

theorem CoeffConvex.add {f g : ℚ → RatPoly} (hf : CoeffConvex f) (hg : CoeffConvex g) :
    CoeffConvex (fun x => f x + g x) := by
  intro a b w h0 h1
  have combine : (1 - w) • (f a + g a) + w • (f b + g b) =
      ((1 - w) • f a + w • f b) + ((1 - w) • g a + w • g b) := by module
  simp only
  rw [combine]
  exact (hf a b w h0 h1).add (hg a b w h0 h1)

theorem CoeffMonotone.add {f g : ℚ → RatPoly} (hf : CoeffMonotone f) (hg : CoeffMonotone g) :
    CoeffMonotone (fun x => f x + g x) :=
  fun _ _ hab => (hf hab).add (hg hab)

theorem line_coeffConvex (p s : RatPoly) (d : ℚ) :
    CoeffConvex (fun x => p + (x / d) • s) := by
  intro a b w _ _
  apply CoeffLE.refl_of_eq
  match_scalars <;> ring

private theorem hinge_chord {k a b w : ℚ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    hinge k ((1 - w) * a + w * b) ≤ (1 - w) * hinge k a + w * hinge k b := by
  have hu : 0 ≤ 1 - w := sub_nonneg.mpr hw1
  apply max_le
  · have hA := mul_le_mul_of_nonneg_left (le_max_left (a - k) (0 : ℚ)) hu
    have hB := mul_le_mul_of_nonneg_left (le_max_left (b - k) (0 : ℚ)) hw0
    unfold hinge
    linarith only [hA, hB]
  · exact add_nonneg
      (mul_nonneg hu (le_max_right (a - k) 0))
      (mul_nonneg hw0 (le_max_right (b - k) 0))

theorem hinge_coeffConvex (k : ℚ) {d : ℚ} (hd : 0 ≤ d) {p : RatPoly} (hp : CoeffNonneg p) :
    CoeffConvex (fun x => (hinge k x / d) • p) := by
  intro a b w h0 h1 t
  simp only [coeff_add, coeff_smul, smul_eq_mul]
  have h := div_le_div_of_nonneg_right (hinge_chord (k := k) (a := a) (b := b) h0 h1) hd
  refine (mul_le_mul_of_nonneg_right h (hp t)).trans_eq ?_
  ring

theorem hinge_coeffMonotone (k : ℚ) {d : ℚ} (hd : 0 ≤ d) {p : RatPoly} (hp : CoeffNonneg p) :
    CoeffMonotone (fun x => (hinge k x / d) • p) := by
  intro a b hab
  exact hp.smul_mono (div_le_div_of_nonneg_right (max_le_max_right _ (sub_le_sub_right hab k)) hd)

theorem regularEnvelope_convex (d m : ℕ) {k : ℕ} (hk : (k + 1) * d ≤ m) :
    CoeffConvex (regularEnvelope d m k) := by
  induction k with
  | zero => exact line_coeffConvex _ _ _
  | succ k ih =>
    have hprev : (k + 1) * d ≤ m := (Nat.mul_le_mul_right d (by omega : k + 1 ≤ k + 2)).trans hk
    exact (ih hprev).add (hinge_coeffConvex _ (by positivity) (coeffLE_iff_sub_nonneg.mp (jump_le_next hk)))

theorem regularEnvelope_monotone (d m : ℕ) {k : ℕ} (hk : (k + 1) * d ≤ m) :
    CoeffMonotone (regularEnvelope d m k) := by
  induction k with
  | zero =>
    intro a b hab
    exact (CoeffLE.refl _).add ((jump_coeffNonneg hk).smul_mono
      (div_le_div_of_nonneg_right hab (by positivity)))
  | succ k ih =>
    have hprev : (k + 1) * d ≤ m := (Nat.mul_le_mul_right d (by omega : k + 1 ≤ k + 2)).trans hk
    exact (ih hprev).add (hinge_coeffMonotone _ (by positivity) (coeffLE_iff_sub_nonneg.mp (jump_le_next hk)))

private theorem last_lattice_admissible {d m : ℕ} (hd : 0 < d) (hm : d ≤ m) :
    1 ≤ m / d ∧ ((m / d - 1) + 1) * d ≤ m := by
  have h1 : 1 ≤ m / d := (Nat.le_div_iff_mul_le hd).mpr (by simpa using hm)
  exact ⟨h1, by
    rw [show (m / d - 1) + 1 = m / d by omega]
    exact Nat.div_mul_le_self m d⟩

theorem interpolationEnvelope_convex {d m : ℕ} (hd : 0 < d) (hm : d ≤ m) :
    CoeffConvex (interpolationEnvelope d m) :=
  (regularEnvelope_convex d m (last_lattice_admissible hd hm).2).add
    (hinge_coeffConvex _ (by positivity) (jump_coeffNonneg (Nat.div_mul_le_self m d)))

theorem interpolationEnvelope_monotone {d m : ℕ} (hd : 0 < d) (hm : d ≤ m) :
    CoeffMonotone (interpolationEnvelope d m) :=
  (regularEnvelope_monotone d m (last_lattice_admissible hd hm).2).add
    (hinge_coeffMonotone _ (by positivity) (jump_coeffNonneg (Nat.div_mul_le_self m d)))

theorem envelope_mono {d m : ℕ} (hd : 0 < d) (hm : d ≤ m) {a b : ℤ} (hab : a ≤ b) :
    CoeffLE (envelope d m a) (envelope d m b) :=
  interpolationEnvelope_monotone hd hm (by exact_mod_cast hab)

theorem chordEnvelope {d m : ℕ} (hd : 0 < d) (hm : d ≤ m) (x ell : ℤ)
    (h0 : 0 ≤ ell) (h1 : ell ≤ (d : ℤ)) :
    CoeffLE (envelope d m (x - ell))
      ((1 - (ell : ℚ) / d) • envelope d m x + ((ell : ℚ) / d) • envelope d m (x - d)) := by
  have hdq : 0 < (d : ℚ) := by exact_mod_cast hd
  have w0 : 0 ≤ (ell : ℚ) / d := div_nonneg (by exact_mod_cast h0) hdq.le
  have w1 : (ell : ℚ) / d ≤ 1 := (div_le_one hdq).mpr (by exact_mod_cast h1)
  have h := interpolationEnvelope_convex hd hm (x : ℚ) ((x - (d : ℤ) : ℤ) : ℚ) _ w0 w1
  have center : (1 - (ell : ℚ) / d) * (x : ℚ) +
      (ell : ℚ) / d * ((x - (d : ℤ) : ℤ) : ℚ) = ((x - ell : ℤ) : ℚ) := by
    push_cast
    field_simp [hdq.ne']
    ring
  rw [center] at h
  exact h

theorem regularEnvelope_coeff_zero (d m k : ℕ) (x : ℚ) :
    (regularEnvelope d m k x).coeff 0 = 1 := by
  induction k with
  | zero => rw [regularEnvelope, coeff_add, coeff_smul, jump_coeff_zero, smul_zero, add_zero, lattice_coeff_zero]
  | succ k ih =>
    simp [regularEnvelope, coeff_sub, ih, jump_coeff_zero]

theorem envelope_coeff_zero (d m : ℕ) (x : ℤ) : (envelope d m x).coeff 0 = 1 := by
  simp [envelope, interpolationEnvelope, regularEnvelope_coeff_zero, jump_coeff_zero]

private theorem lattice_add_jump (d m j : ℕ) :
    lattice d m j + jump d m (j + 1) = lattice d m (j + 1) := by
  rw [jump, Nat.add_sub_cancel]
  abel

/-- At or after its last knot, the ordinary envelope follows the next full line. -/
theorem regularEnvelope_last_line {d m j : ℕ} (hd : 0 < d) {x : ℚ} (hx : (j : ℚ) * d ≤ x) :
    regularEnvelope d m j x = lattice d m j + ((x - (j : ℚ) * d) / d) • jump d m (j + 1) := by
  have hdq : 0 < (d : ℚ) := by exact_mod_cast hd
  induction j with
  | zero => simp [regularEnvelope]
  | succ j ih =>
    have hxprev : (j : ℚ) * d ≤ x := by
      push_cast at hx
      nlinarith
    rw [regularEnvelope, ih hxprev]
    have hhinge : hinge (((j + 1 : ℕ) : ℚ) * d) x = x - ((j + 1 : ℕ) : ℚ) * d :=
      max_eq_left (sub_nonneg.mpr hx)
    rw [hhinge]
    calc
      _ = lattice d m j + jump d m (j + 1) +
          ((x - ((j + 1 : ℕ) : ℚ) * d) / d) • jump d m (j + 2) := by
        match_scalars <;> field_simp [hdq.ne']; all_goals ring
      _ = _ := by rw [lattice_add_jump]

/-- Later knots disappear at or before the right endpoint of an earlier interval. -/
theorem regularEnvelope_truncate {d m j k : ℕ} (hjk : j ≤ k) {x : ℚ}
    (hx : x ≤ ((j + 1 : ℕ) : ℚ) * d) :
    regularEnvelope d m k x = regularEnvelope d m j x := by
  induction k, hjk using Nat.le_induction with
  | base => rfl
  | succ k hjk ih =>
    rw [regularEnvelope, ih]
    have hk : x ≤ ((k + 1 : ℕ) : ℚ) * d := hx.trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ hjk) (by positivity))
    have hzero : hinge (((k + 1 : ℕ) : ℚ) * d) x = 0 := max_eq_right (sub_nonpos.mpr hk)
    rw [hzero, zero_div, zero_smul, add_zero]

theorem interpolationEnvelope_first_line {d m : ℕ} (hd : 0 < d) (hm : d ≤ m) {x : ℚ}
    (hx : x ≤ d) :
    interpolationEnvelope d m x = u ^ m + (x / d) • jump d m 1 := by
  have h1 := (last_lattice_admissible hd hm).1
  have tail : x ≤ ((m / d : ℕ) : ℚ) * d := hx.trans
    ((le_mul_iff_one_le_left (show 0 < (d : ℚ) by exact_mod_cast hd)).mpr
      (by exact_mod_cast h1))
  have hzero : hinge (((m / d : ℕ) : ℚ) * d) x = 0 := max_eq_right (sub_nonpos.mpr tail)
  simp only [interpolationEnvelope]
  rw [regularEnvelope_truncate (j := 0) (k := m / d - 1) (Nat.zero_le _) (by simpa using hx),
    hzero, zero_div, zero_smul, add_zero]
  simp [regularEnvelope]

theorem interpolationEnvelope_full_line {d m j : ℕ} (hd : 0 < d) (hj : (j + 1) * d ≤ m)
    {x : ℚ} (hlo : (j : ℚ) * d ≤ x) (hhi : x ≤ ((j + 1 : ℕ) : ℚ) * d) :
    interpolationEnvelope d m x =
      lattice d m j + ((x - (j : ℚ) * d) / d) • jump d m (j + 1) := by
  have hjJ : j + 1 ≤ m / d := (Nat.le_div_iff_mul_le hd).mpr hj
  have tail : x ≤ ((m / d : ℕ) : ℚ) * d := hhi.trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hjJ) (by positivity))
  have hzero : hinge (((m / d : ℕ) : ℚ) * d) x = 0 := max_eq_right (sub_nonpos.mpr tail)
  simp only [interpolationEnvelope]
  rw [regularEnvelope_truncate (j := j) (k := m / d - 1) (by omega) hhi,
    hzero, zero_div, zero_smul, add_zero]
  exact regularEnvelope_last_line hd hlo

theorem interpolationEnvelope_short_line {d m : ℕ} (hd : 0 < d) (hm : d ≤ m)
    {x : ℚ} (hx : ((m / d : ℕ) : ℚ) * d ≤ x) :
    interpolationEnvelope d m x = lattice d m (m / d) +
      (2 * (x - ((m / d : ℕ) : ℚ) * d) / d) • jump d m (m / d) := by
  have hdq : 0 < (d : ℚ) := by exact_mod_cast hd
  let j := m / d - 1
  have h1 := (last_lattice_admissible hd hm).1
  have hJ : m / d = j + 1 := by dsimp [j]; omega
  have hxprev : (j : ℚ) * d ≤ x := by
    rw [hJ] at hx
    push_cast at hx
    nlinarith
  simp only [interpolationEnvelope]
  change regularEnvelope d m j x + (hinge (((m / d : ℕ) : ℚ) * d) x / (d : ℚ)) •
    jump d m (m / d) = _
  rw [regularEnvelope_last_line hd hxprev, show hinge (((m / d : ℕ) : ℚ) * d) x =
    x - ((m / d : ℕ) : ℚ) * d from max_eq_left (sub_nonneg.mpr hx), hJ]
  calc
    _ = lattice d m j + jump d m (j + 1) +
      (2 * (x - ((j + 1 : ℕ) : ℚ) * d) / d) • jump d m (j + 1) := by
      match_scalars <;> field_simp [hdq.ne']; all_goals ring
    _ = _ := by rw [lattice_add_jump]

/-- The base coefficient for every positive size when m = d. -/
theorem envelope_base_coeff {d t : ℕ} (hd : 0 < d) (ht : t ≠ 0) (x : ℤ) (hx : x ≤ (d : ℤ)) :
    (envelope d d x).coeff t = (1 + (x : ℚ) / d) * (d.choose t : ℚ) := by
  rw [envelope, interpolationEnvelope_first_line hd le_rfl (by exact_mod_cast hx)]
  have hj : (0 + 1) * d ≤ d := by simp
  rw [jump_succ_factor (j := 0) hj, coeff_add, coeff_smul, smul_eq_mul]
  simp only [zero_add, one_mul, Nat.sub_self, pow_zero, increment, coeff_sub, coeff_u_pow,
    Polynomial.coeff_one, ite_eq_right ht, sub_zero]
  ring

/-- Both interpolation formulas give the prescribed lattice value, including
the final lattice point where the short tail would begin. -/
theorem envelope_lattice {d m j : ℕ} (hd : 0 < d) (hm : d ≤ m) (hj : j * d ≤ m) :
    envelope d m ((j * d : ℕ) : ℤ) = lattice d m j := by
  unfold envelope
  push_cast
  by_cases full : (j + 1) * d ≤ m
  · rw [interpolationEnvelope_full_line hd full le_rfl (by push_cast; nlinarith),
      sub_self, zero_div, zero_smul, add_zero]
  · have floorEq : m / d = j := by
      apply le_antisymm
      · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hd).mpr (lt_of_not_ge full))
      · exact (Nat.le_div_iff_mul_le hd).mpr hj
    rw [interpolationEnvelope_short_line hd hm (by rw [floorEq]), floorEq,
      sub_self, mul_zero, zero_div, zero_smul, add_zero]

theorem envelope_zero_slots (d : ℕ) : envelope d 0 0 = 1 := by
  simp [envelope, interpolationEnvelope, regularEnvelope]

/-- At the empty exposure of a graph with n/(2d) untouched blocks. -/
theorem envelope_untouched_blocks {d : ℕ} (hd : 0 < d) (j : ℕ) :
    envelope d (j * d) ((j * d : ℕ) : ℤ) = block d ^ j := by
  cases j with
  | zero => simpa only [Nat.zero_mul, Nat.cast_zero, pow_zero] using envelope_zero_slots d
  | succ j =>
    have hm : d ≤ (j + 1) * d := by simp [Nat.add_mul]
    rw [envelope_lattice hd hm le_rfl, lattice, Nat.sub_self, pow_zero, one_mul]

end

end KiwiLean.R549
