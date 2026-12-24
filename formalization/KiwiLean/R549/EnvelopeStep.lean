module

public import KiwiLean.R549.Envelope

@[expose] public section

/-!
# R549: the concrete derivative step for the residual envelope

The degree parameter and slot count are natural numbers, and the exposed-state
coordinate is integral. Interpolation values are exact rational polynomials.
-/

namespace KiwiLean.R549

open Polynomial

noncomputable section

private theorem lattice_of_remainder {d m j b : ℕ} (hm : m = j * d + b) :
    lattice d m j = u ^ b * block d ^ j := by
  have ha : m - j * d = b := by omega
  rw [lattice, ha]

private theorem jump_of_remainder {d m j b : ℕ} (hm : m = (j + 1) * d + b) :
    jump d m (j + 1) = u ^ b * block d ^ j * increment d := by
  have ha : m - (j + 1) * d = b := by omega
  have hj : (j + 1) * d ≤ m := by omega
  rw [jump_succ_factor hj, ha]

private theorem slope_jump_of_remainder {d m j b : ℕ} (hm : m = (j + 1) * d + b) :
    (1 / (d : ℚ)) • jump d m (j + 1) = normalizedSlope d b j := by
  rw [jump_of_remainder hm, normalizedSlope]

/-- At x up to d the high and low child values use one line through 0. -/
theorem oneStep_first_interval {d m : ℕ} (hd : 0 < d) (hm : d < m)
    {x : ℚ} (hx : 0 ≤ x) (hxd : x ≤ d) :
    CoeffLE
      (((m : ℚ) - x) • interpolationEnvelope d (m - 1) x +
        (2 * x) • interpolationEnvelope d (m - 1) (x - d))
      (derivative (interpolationEnvelope d m x)) := by
  have hdq : 0 < (d : ℚ) := by exact_mod_cast hd
  have hm0 : d ≤ m := hm.le
  have hm1 : d ≤ m - 1 := by omega
  let A := u ^ (m - 1)
  let T := normalizedSlope d (m - 1 - d) 0
  let V := normalizedSlope d (m - d) 0
  have hT : (1 / (d : ℚ)) • jump d (m - 1) 1 = T := by
    exact slope_jump_of_remainder (j := 0) (by simp; omega)
  have hV : (1 / (d : ℚ)) • jump d m 1 = V := by
    exact slope_jump_of_remainder (j := 0) (by simp; omega)
  have hTnonneg : CoeffNonneg T := by
    rw [← hT]
    exact (jump_coeffNonneg (by simpa using hm1)).smul (by positivity)
  have high : interpolationEnvelope d (m - 1) x = A + x • T := by
    rw [interpolationEnvelope_first_line hd hm1 hxd, ← hT, smul_smul]
    congr 1
    rw [div_eq_mul_inv, one_div]
  have low : interpolationEnvelope d (m - 1) (x - d) = A + (x - d) • T := by
    rw [interpolationEnvelope_first_line hd hm1 (by linarith), ← hT, smul_smul]
    congr 1
    rw [div_eq_mul_inv, one_div]
  have parent : interpolationEnvelope d m x = u ^ m + x • V := by
    rw [interpolationEnvelope_first_line hd hm0 hxd, ← hV, smul_smul]
    congr 1
    rw [div_eq_mul_inv, one_div]
  have derivativeV : derivative V = A + ((m : ℚ) - d) • T := by
    have hu : m - d + (d - 1) = m - 1 := by omega
    have ha : m - d - 1 = m - 1 - d := by omega
    rw [show V = normalizedSlope d (m - d) 0 from rfl, derivative_normalizedSlope hd,
      hu, ha, Nat.cast_sub hm0]
    simp [A, T, add_comm]
  rw [high, low, parent, derivative_add, derivative_smul, derivative_u_pow, derivativeV]
  exact first_branch hx hxd hTnonneg

private theorem child_index {d m j b : ℕ} (hm : m = (j + 1) * d + b) (hb : 0 < b) :
    (j + 1) * d ≤ m - 1 := by omega

private theorem upper_index_eq {d m j : ℕ} (hd : 0 < d)
    (hlo : (j + 1) * d ≤ m) (hhi : m < (j + 2) * d) :
    m / d = j + 1 := by
  apply le_antisymm
  · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hd).mpr hhi)
  · exact (Nat.le_div_iff_mul_le hd).mpr hlo

/-- Child value at x-d: it is always on the full piece immediately to the left. -/
private theorem child_low_line {d m j b : ℕ} (hd : 0 < d) (hb : 0 < b)
    (hm : m = (j + 1) * d + b) {y : ℚ} (hy : 0 ≤ y) (hyd : y ≤ d) :
    interpolationEnvelope d (m - 1) ((((j + 1 : ℕ) : ℚ) * d + y) - d) =
      lattice d (m - 1) j + (y / d) • jump d (m - 1) (j + 1) := by
  have hcoordinate : (((j + 1 : ℕ) : ℚ) * d + y) - d = (j : ℚ) * d + y := by
    push_cast
    ring
  rw [hcoordinate, interpolationEnvelope_full_line hd (child_index hm hb) (by linarith)
    (by push_cast; nlinarith), add_sub_cancel_left]

/-- Child line at x. The slope is the next jump on a full piece, and twice
the current jump on the short tail, including the rollover b = d. -/
private theorem child_high_line {d m j b : ℕ} (hd : 0 < d) (hb : 0 < b)
    (hm : m = (j + 1) * d + b) {y : ℚ} (hy : 0 ≤ y) (hyd : y ≤ d) :
    ∃ T : RatPoly,
      interpolationEnvelope d (m - 1) (((j + 1 : ℕ) : ℚ) * d + y) =
        lattice d (m - 1) (j + 1) + y • T ∧
      CoeffLE T ((2 / (d : ℚ)) • jump d (m - 1) (j + 1)) ∧
      (d < b → T = normalizedSlope d (b - d - 1) (j + 1)) ∧
      (b ≤ d → T = (2 / (d : ℚ)) • jump d (m - 1) (j + 1)) := by
  have hdq : 0 < (d : ℚ) := by exact_mod_cast hd
  have hAdmissible := child_index hm hb
  have hdm : d ≤ m - 1 := by
    have h1 : d ≤ (j + 1) * d := by simp [Nat.add_mul]
    exact h1.trans hAdmissible
  have hnext : (j + 2) * d = (j + 1) * d + d := by ring
  by_cases full : d < b
  · have fullAdmissible : (j + 2) * d ≤ m - 1 := by omega
    let T := (1 / (d : ℚ)) • jump d (m - 1) (j + 2)
    refine ⟨T, ?_, ?_, fun _ => ?_, fun no => (not_le_of_gt full no).elim⟩
    · rw [interpolationEnvelope_full_line hd fullAdmissible (by linarith) (by push_cast; nlinarith),
        add_sub_cancel_left, show T = (1 / (d : ℚ)) • jump d (m - 1) (j + 2) from rfl, smul_smul]
      congr 1
      rw [div_eq_mul_inv, one_div]
    · have h := (next_jump_le_twice fullAdmissible).smul (c := 1 / (d : ℚ)) (by positivity)
      rw [smul_smul, show (1 / (d : ℚ)) * 2 = 2 / d by ring] at h
      exact h
    · exact slope_jump_of_remainder (j := j + 1) (by change m - 1 = (j + 2) * d + (b - d - 1); omega)
  · have floorEq : (m - 1) / d = j + 1 :=
      upper_index_eq hd hAdmissible (by omega)
    let T := (2 / (d : ℚ)) • jump d (m - 1) (j + 1)
    refine ⟨T, ?_, CoeffLE.refl _, fun no => (full no).elim, fun _ => rfl⟩
    rw [interpolationEnvelope_short_line hd hdm (by rw [floorEq]; linarith), floorEq,
      add_sub_cancel_left, show T = (2 / (d : ℚ)) • jump d (m - 1) (j + 1) from rfl, smul_smul]
    congr 1
    ring

private theorem later_high_factor {d m j b : ℕ} (hm : m = (j + 1) * d + b) (hb : 0 < b) :
    lattice d (m - 1) (j + 1) = u ^ (b - 1) * block d ^ (j + 1) :=
  lattice_of_remainder (by omega)

private theorem later_low_factor {d m j b : ℕ} (hm : m = (j + 1) * d + b) (hb : 0 < b) :
    lattice d (m - 1) j = u ^ (b - 1 + d) * block d ^ j := by
  have hindex : (j + 1) * d = j * d + d := by ring
  exact lattice_of_remainder (by omega)

private theorem later_jump_factor {d m j b : ℕ} (hm : m = (j + 1) * d + b) (hb : 0 < b) :
    jump d (m - 1) (j + 1) = u ^ (b - 1) * block d ^ j * increment d :=
  jump_of_remainder (by omega)

private theorem parent_lattice_derivative {d m j b : ℕ} (hd : 0 < d) (hb : 0 < b)
    (hm : m = (j + 1) * d + b) :
    derivative (lattice d m (j + 1)) =
      (b : ℚ) • lattice d (m - 1) (j + 1) +
        (2 * ((j + 1 : ℕ) : ℚ) * d) • lattice d (m - 1) j := by
  rw [lattice_of_remainder hm, derivative_lattice_product,
    later_high_factor hm hb, later_low_factor hm hb,
    show b + (d - 1) = b - 1 + d by omega, Nat.add_sub_cancel]

private theorem parent_full_slope_derivative {d m j b : ℕ} (hd : 0 < d) (hb : 0 < b)
    (full : d ≤ b) (hm : m = (j + 1) * d + b) {T : RatPoly}
    (TFull : d < b → T = normalizedSlope d (b - d - 1) (j + 1)) :
    derivative ((1 / (d : ℚ)) • jump d m (j + 2)) =
      lattice d (m - 1) (j + 1) + (2 * ((j + 1 : ℕ) : ℚ)) • jump d (m - 1) (j + 1) +
        ((b : ℚ) - d) • T := by
  have hindex : (j + 2) * d = (j + 1) * d + d := by ring
  have hrem : m = (j + 2) * d + (b - d) := by omega
  have leading :
      ((b - d : ℕ) : ℚ) • normalizedSlope d (b - d - 1) (j + 1) = ((b : ℚ) - d) • T := by
    rw [Nat.cast_sub full]
    by_cases h : d < b
    · rw [TFull h]
    · have heq : b = d := by omega
      simp [heq]
  rw [slope_jump_of_remainder (j := j + 1) (by simpa using hrem),
    derivative_normalizedSlope hd, leading,
    show b - d + (d - 1) = b - 1 by omega, Nat.add_sub_cancel,
    ← later_jump_factor hm hb, ← later_high_factor hm hb]
  abel

private theorem parent_short_slope_derivative {d m j b : ℕ} (hd : 0 < d) (hb : 0 < b)
    (hm : m = (j + 1) * d + b) :
    derivative ((2 / (d : ℚ)) • jump d m (j + 1)) =
      (2 * (b : ℚ) / d) • jump d (m - 1) (j + 1) +
        (4 * (((j + 1 : ℕ) : ℚ) - 1)) • jump d (m - 1) j + (2 : ℚ) • lattice d (m - 1) j := by
  have asSlope : (2 / (d : ℚ)) • jump d m (j + 1) = (2 : ℚ) • normalizedSlope d b j := by
    rw [jump_of_remainder hm, normalizedSlope, smul_smul]
    congr 1
    ring
  have prevFactor :
      (4 * (j : ℚ)) • (u ^ (b + (d - 1)) * block d ^ (j - 1) * increment d) =
        (4 * (j : ℚ)) • jump d (m - 1) j := by
    cases j with
    | zero => simp
    | succ k =>
      have hindex : (k + 1 + 1) * d = (k + 1) * d + d := by ring
      have hprev : m - 1 = (k + 1) * d + (b + (d - 1)) := by omega
      rw [jump_of_remainder hprev, Nat.add_sub_cancel]
  rw [asSlope, derivative_smul, derivative_normalizedSlope hd]
  calc
    _ = (2 * (b : ℚ) / d) • jump d (m - 1) (j + 1) +
          (4 * (j : ℚ)) • (u ^ (b + (d - 1)) * block d ^ (j - 1) * increment d) +
          (2 : ℚ) • lattice d (m - 1) j := by
      rw [later_jump_factor hm hb, later_low_factor hm hb,
        show b - 1 + d = b + (d - 1) by omega]
      unfold normalizedSlope
      module
    _ = _ := by
      rw [prevFactor, show (((j + 1 : ℕ) : ℚ) - 1) = (j : ℚ) by push_cast; ring]

/-- Concrete later-interval derivative bound, including the case when the
parent is full and the child has just switched to its short-interval slope. -/
theorem oneStep_later_interval {d m j b : ℕ} (hd : 0 < d) (hb : 0 < b)
    (hm : m = (j + 1) * d + b) {y : ℚ} (hy : 0 ≤ y) (hyd : y ≤ d) :
    CoeffLE
      (((b : ℚ) - y) • interpolationEnvelope d (m - 1) (((j + 1 : ℕ) : ℚ) * d + y) +
        (2 * (((j + 1 : ℕ) : ℚ) * d + y)) •
          interpolationEnvelope d (m - 1) ((((j + 1 : ℕ) : ℚ) * d + y) - d))
      (derivative (interpolationEnvelope d m (((j + 1 : ℕ) : ℚ) * d + y))) := by
  have hdq : 0 < (d : ℚ) := by exact_mod_cast hd
  have low := child_low_line hd hb hm hy hyd
  obtain ⟨T, high, hT, TFull, TShort⟩ := child_high_line hd hb hm hy hyd
  have hindex : (j + 2) * d = (j + 1) * d + d := by ring
  have hdm : d ≤ m := by
    have hjd : d ≤ (j + 1) * d := by simp [Nat.add_mul]
    omega
  have hAdmissible := child_index hm hb
  have jumpAsSub : jump d (m - 1) (j + 1) =
      lattice d (m - 1) (j + 1) - lattice d (m - 1) j := by simp [jump]
  rw [low, high]
  by_cases full : d ≤ b
  · have fullAdmissible : (j + 2) * d ≤ m := by omega
    have parent :
        interpolationEnvelope d m (((j + 1 : ℕ) : ℚ) * d + y) =
          lattice d m (j + 1) + y • ((1 / (d : ℚ)) • jump d m (j + 2)) := by
      rw [interpolationEnvelope_full_line hd fullAdmissible (by linarith) (by push_cast; nlinarith),
        add_sub_cancel_left, smul_smul]
      congr 1
      rw [div_eq_mul_inv, one_div]
    rw [parent, derivative_add, derivative_smul, parent_lattice_derivative hd hb hm,
      parent_full_slope_derivative hd hb full hm TFull, jumpAsSub] at *
    exact full_branch hdq hy hyd hT
  · have short : b < d := lt_of_not_ge full
    have floorEq : m / d = j + 1 := upper_index_eq hd (by omega) (by omega)
    have parent :
        interpolationEnvelope d m (((j + 1 : ℕ) : ℚ) * d + y) =
          lattice d m (j + 1) + y • ((2 / (d : ℚ)) • jump d m (j + 2 - 1)) := by
      rw [interpolationEnvelope_short_line hd hdm (by rw [floorEq]; linarith), floorEq,
        add_sub_cancel_left, show j + 2 - 1 = j + 1 by omega, smul_smul]
      congr 1
      ring
    rw [show j + 2 - 1 = j + 1 by omega] at parent
    have hscale : y • ((2 / (d : ℚ)) • jump d (m - 1) (j + 1)) =
        (2 * y / d) • jump d (m - 1) (j + 1) := by module
    rw [parent, derivative_add, derivative_smul, parent_lattice_derivative hd hb hm,
      parent_short_slope_derivative hd hb hm, TShort short.le, hscale, jumpAsSub]
    have hslack := twice_jump_le_lattice hAdmissible
    rw [jumpAsSub] at hslack
    cases j with
    | zero =>
      simpa using short_branch_one hdq hy hslack
    | succ k =>
      have hprev := next_jump_le_twice (j := k) hAdmissible
      rw [jumpAsSub] at hprev
      have h1 : (1 : ℚ) ≤ ((k + 1 + 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 1 ≤ k + 1 + 1)
      exact short_branch hdq h1 hy hprev hslack

private theorem later_decomposition {d m a : ℕ} (hd : 0 < d) (ha : d < a) (ham : a ≤ m) :
    ∃ j b y : ℕ, m = (j + 1) * d + b ∧ 0 < b ∧
      a = (j + 1) * d + y ∧ 0 < y ∧ y ≤ d := by
  let q := (a - 1) / d
  let y := (a - 1) % d + 1
  have hq : 1 ≤ q := (Nat.le_div_iff_mul_le hd).mpr (by simp; omega)
  have hy : 0 < y := by dsimp [y]; omega
  have hyd : y ≤ d := by
    have hp := Nat.mod_lt (a - 1) hd
    dsimp [y]
    omega
  have hsplit := Nat.mod_add_div (a - 1) d
  have haEq : a = q * d + y := by
    dsimp [q, y]
    rw [Nat.mul_comm d ((a - 1) / d)] at hsplit
    omega
  let b := m - q * d
  have hb : 0 < b := by dsimp [b]; omega
  have hqEq : q = q - 1 + 1 := by omega
  refine ⟨q - 1, b, y, ?_, hb, ?_, hy, hyd⟩
  · rw [← hqEq]
    dsimp [b]
    omega
  · rw [← hqEq]
    exact haEq

/-- R549 (6) to the derivative bound, for all actual nonnegative integer states. -/
theorem oneStepEnvelope {d m : ℕ} (hd : 0 < d) (hm : d < m)
    {x : ℤ} (hx : 0 ≤ x) (hxm : x ≤ (m : ℤ)) :
    CoeffLE
      (((m : ℚ) - (x : ℚ)) • envelope d (m - 1) x + (2 * (x : ℚ)) • envelope d (m - 1) (x - d))
      (derivative (envelope d m x)) := by
  unfold envelope
  push_cast
  by_cases first : x ≤ (d : ℤ)
  · exact oneStep_first_interval hd hm (by exact_mod_cast hx) (by exact_mod_cast first)
  · let a := x.toNat
    have ha : (a : ℤ) = x := Int.toNat_of_nonneg hx
    have hda : d < a := by
      have : (d : ℤ) < (a : ℤ) := ha ▸ lt_of_not_ge first
      exact_mod_cast this
    have ham : a ≤ m := by
      have : (a : ℤ) ≤ (m : ℤ) := ha ▸ hxm
      exact_mod_cast this
    obtain ⟨j, b, y, hmEq, hb, haEq, hy, hyd⟩ := later_decomposition hd hda ham
    have hxEq : (x : ℚ) = (((j + 1 : ℕ) : ℚ) * d + y) := by
      have hcast : (x : ℚ) = (a : ℚ) := by exact_mod_cast ha.symm
      rw [hcast]
      exact_mod_cast haEq
    have hmass : (m : ℚ) - (x : ℚ) = (b : ℚ) - (y : ℚ) := by
      rw [hmEq, hxEq]
      push_cast
      ring
    rw [hmass, hxEq]
    exact oneStep_later_interval hd hb hmEq (by positivity) (by exact_mod_cast hyd)

end

end KiwiLean.R549
