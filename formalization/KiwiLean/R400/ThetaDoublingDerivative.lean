module

public import KiwiLean.R400.JacobiProductBound

@[expose] public section

/-!
# Derive the lambda differential law from duplication and the cusp

Instead of compactifying the modular quotient, relate the normalized
logarithmic derivative to the same expression at 2τ. The only inputs
here are the two square duplication identities, nonvanishing, and one
explicit limiting value. This is the differential step, not a claim
about the covering map itself.
-/

namespace KiwiLean.R400.ThetaDoublingDerivative

open JacobiProduct Filter Set
open scoped Topology
noncomputable section

def normalizedRate (A B : ℂ → ℂ) (τ : ℂ) : ℂ :=
  (4 * (logDeriv B τ - logDeriv A τ)) /
    (Complex.I * (Real.pi : ℂ) * (A τ ^ 4 - B τ ^ 4))

private theorem twice_upper {τ : ℂ} (inside : τ ∈ upper) : 2 * τ ∈ upper := by
  change 0 < τ.im at inside
  change 0 < (2 * τ).im
  simpa [Complex.mul_im] using mul_pos (by norm_num : (0 : ℝ) < 2) inside

structure DuplicationData (A B : ℂ → ℂ) : Prop where
  diffA : ∀ τ ∈ upper, DifferentiableAt ℂ A τ
  diffB : ∀ τ ∈ upper, DifferentiableAt ℂ B τ
  nonzero : ∀ τ ∈ upper, A τ ≠ 0 ∧ B τ ≠ 0 ∧ A τ ^ 4 - B τ ^ 4 ≠ 0
  squareA : ∀ τ ∈ upper, A τ ^ 2 = A (2 * τ) ^ 2 + B (2 * τ) ^ 2
  squareB : ∀ τ ∈ upper, B τ ^ 2 = 2 * (A (2 * τ) * B (2 * τ))

theorem normalizedRate_double (A B : ℂ → ℂ) (data : DuplicationData A B) {τ : ℂ}
    (inside : τ ∈ upper) : normalizedRate A B (2 * τ) = normalizedRate A B τ := by
  have ins2 := twice_upper inside
  have upperNear := isOpen_upper.mem_nhds inside
  have Ahere := (data.diffA _ inside).hasDerivAt
  have Bhere := (data.diffB _ inside).hasDerivAt
  have twoLinear : HasDerivAt (fun τ : ℂ => 2 * τ) 2 τ :=
    hasDerivAt_const_mul (x := τ) (2 : ℂ)
  have Athere : HasDerivAt (fun z => A (2 * z)) (deriv A (2 * τ) * 2) τ :=
    (data.diffA _ ins2).hasDerivAt.comp τ twoLinear
  have Bthere : HasDerivAt (fun z => B (2 * z)) (deriv B (2 * τ) * 2) τ :=
    (data.diffB _ ins2).hasDerivAt.comp τ twoLinear
  have Aeq : (fun z => A z ^ 2) =ᶠ[𝓝 τ] fun z => A (2 * z) ^ 2 + B (2 * z) ^ 2 := by
    filter_upwards [upperNear] with z hz
    exact data.squareA z hz
  have Beq : (fun z => B z ^ 2) =ᶠ[𝓝 τ] fun z => 2 * (A (2 * z) * B (2 * z)) := by
    filter_upwards [upperNear] with z hz
    exact data.squareB z hz
  have dA :
      2 * A τ * deriv A τ = 4 * (A (2 * τ) * deriv A (2 * τ) + B (2 * τ) * deriv B (2 * τ)) := by
    have d₁ : HasDerivAt (fun z => A z ^ 2) (2 * A τ * deriv A τ) τ := by
      convert Ahere.pow 2 using 1
      norm_num
    have d₂ : HasDerivAt (fun z => A (2 * z) ^ 2 + B (2 * z) ^ 2)
        (4 * (A (2 * τ) * deriv A (2 * τ) + B (2 * τ) * deriv B (2 * τ))) τ := by
      convert (Athere.pow 2).add (Bthere.pow 2) using 1
      norm_num
      ring
    rw [← d₁.deriv, Aeq.deriv_eq, d₂.deriv]
  have dB :
      2 * B τ * deriv B τ = 4 * (deriv A (2 * τ) * B (2 * τ) + A (2 * τ) * deriv B (2 * τ)) := by
    have d₁ : HasDerivAt (fun z => B z ^ 2) (2 * B τ * deriv B τ) τ := by
      convert Bhere.pow 2 using 1
      norm_num
    have d₂ : HasDerivAt (fun z => 2 * (A (2 * z) * B (2 * z)))
        (4 * (deriv A (2 * τ) * B (2 * τ) + A (2 * τ) * deriv B (2 * τ))) τ := by
      convert (Athere.mul Bthere).const_mul 2 using 1
      ring
    rw [← d₁.deriv, Beq.deriv_eq, d₂.deriv]
  obtain ⟨A0, B0, den0⟩ := data.nonzero τ inside
  obtain ⟨A2, B2, den2⟩ := data.nonzero (2 * τ) ins2
  let a := A (2 * τ)
  let b := B (2 * τ)
  let la := logDeriv A (2 * τ)
  let lb := logDeriv B (2 * τ)
  let LA := logDeriv A τ
  let LB := logDeriv B τ
  have sqA : A τ ^ 2 = a ^ 2 + b ^ 2 := data.squareA τ inside
  have sqB : B τ ^ 2 = 2 * (a * b) := data.squareB τ inside
  have pa : a * la = deriv A (2 * τ) := by
    change a * (deriv A (2 * τ) / a) = _
    field_simp [show a ≠ 0 from A2]
  have pb : b * lb = deriv B (2 * τ) := by
    change b * (deriv B (2 * τ) / b) = _
    field_simp [show b ≠ 0 from B2]
  have pA : A τ * LA = deriv A τ := by unfold LA; rw [logDeriv_apply]; field_simp
  have pB : B τ * LB = deriv B τ := by unfold LB; rw [logDeriv_apply]; field_simp
  have eqLA : A τ ^ 2 * LA = 2 * (a ^ 2 * la + b ^ 2 * lb) := by
    rw [← pA, ← pa, ← pb] at dA
    linear_combination dA / 2
  have eqLB : LB = la + lb := by
    rw [← pB, ← pa, ← pb] at dB
    have equal : B τ ^ 2 * LB = B τ ^ 2 * (la + lb) := by
      nth_rw 2 [sqB]
      linear_combination dB / 2
    exact mul_left_cancel₀ (pow_ne_zero 2 B0) equal
  have difference : (LB - LA) * (a ^ 2 + b ^ 2) = (lb - la) * (a ^ 2 - b ^ 2) := by
    calc
      _ = LB * (a ^ 2 + b ^ 2) - A τ ^ 2 * LA := by rw [sqA]; ring
      _ = _ := by rw [eqLB, eqLA]; ring
  have denominator : A τ ^ 4 - B τ ^ 4 = (a ^ 2 - b ^ 2) ^ 2 := by
    calc
      _ = (A τ ^ 2) ^ 2 - (B τ ^ 2) ^ 2 := by ring
      _ = _ := by rw [sqA, sqB]; ring
  have denominator2 : a ^ 4 - b ^ 4 = (a ^ 2 + b ^ 2) * (a ^ 2 - b ^ 2) := by ring
  have phaseNZ : Complex.I * (Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (by exact_mod_cast Real.pi_ne_zero)
  change 4 * (lb - la) / (Complex.I * (Real.pi : ℂ) * (a ^ 4 - b ^ 4)) =
    4 * (LB - LA) / (Complex.I * (Real.pi : ℂ) * (A τ ^ 4 - B τ ^ 4))
  apply (div_eq_div_iff (mul_ne_zero phaseNZ den2) (mul_ne_zero phaseNZ den0)).mpr
  rw [denominator, denominator2]
  calc
    _ = (4 * (Complex.I * (Real.pi : ℂ)) * (a ^ 2 - b ^ 2)) *
        ((lb - la) * (a ^ 2 - b ^ 2)) := by ring
    _ = _ := by rw [← difference]; ring

/-- The conditional cusp input in a form with a concrete sequence, so
the remainder is an ordinary analytic limit rather than modular quotient
compactification. -/
def DoublingLimit (A B : ℂ → ℂ) : Prop :=
  ∀ τ ∈ upper, Tendsto (fun n : ℕ => normalizedRate A B ((2 : ℂ) ^ n * τ)) atTop (𝓝 1)

theorem normalizedRate_one_of_doublingLimit (A B : ℂ → ℂ) (data : DuplicationData A B)
    (cusp : DoublingLimit A B) {τ : ℂ} (inside : τ ∈ upper) :
    normalizedRate A B τ = 1 := by
  have fixed (n : ℕ) : (2 : ℂ) ^ n * τ ∈ upper ∧
      normalizedRate A B ((2 : ℂ) ^ n * τ) = normalizedRate A B τ := by
    induction n with
    | zero => simpa using inside
    | succ n ih =>
      rw [pow_succ', mul_assoc]
      exact ⟨twice_upper ih.1, (normalizedRate_double A B data ih.1).trans ih.2⟩
  have seq : (fun n : ℕ => normalizedRate A B ((2 : ℂ) ^ n * τ)) =
      (fun _ => normalizedRate A B τ) := funext fun n => (fixed n).2
  have constant : Tendsto (fun n : ℕ => normalizedRate A B ((2 : ℂ) ^ n * τ))
      atTop (𝓝 (normalizedRate A B τ)) := by
    rw [seq]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique constant (cusp τ inside)

end
end KiwiLean.R400.ThetaDoublingDerivative
