module

public import KiwiLean.S0282.Parameters
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace KiwiLean.S0282

open scoped BigOperators Pointwise

noncomputable section

def explicitVectorCell {D : ℕ} (C : ExplicitShellConstruction D) : Finset (Fin (D ^ 10) → ℤ) :=
  cell (sphere D (D ^ 10) C.R) (syndromeInt C.construction.H) C.construction.s

def explicitA {D : ℕ} (C : ExplicitShellConstruction D) : Finset ℤ :=
  embeddedCell D (explicitVectorCell C)

def explicitS {D : ℕ} (C : ExplicitShellConstruction D) : Finset ℤ :=
  embeddedShellSums D (explicitVectorCell C) C.R (D ^ 8)

def explicitN {D : ℕ} (C : ExplicitShellConstruction D) : ℕ :=
  (explicitA C).card

def explicitQ {D : ℕ} (C : ExplicitShellConstruction D) : ℕ :=
  C.q ^ (32 * D ^ 8)

def explicitSphereN {D : ℕ} (C : ExplicitShellConstruction D) : ℕ :=
  (sphere D (D ^ 10) C.R).card

lemma explicitA_card {D : ℕ} (C : ExplicitShellConstruction D) (hD : 0 < D) :
    explicitN C = (explicitVectorCell C).card := by
  simpa [explicitN, explicitA, explicitVectorCell] using
    (embeddedCell_card_sphere (m := D) (d := D ^ 10) (R := C.R) (q := C.q)
      (ℓ := 32 * D ^ 8) (by omega) C.construction.H C.construction.s)

lemma explicit_sumset_card_le {D : ℕ} (C : ExplicitShellConstruction D) :
    (explicitA C + explicitA C).card ≤ (4 * D + 1) ^ (D ^ 10) := by
  simpa [explicitA, explicitVectorCell] using
    (card_embeddedCell_add_sphere_le (m := D) (d := D ^ 10) (R := C.R) (q := C.q)
      (ℓ := 32 * D ^ 8) C.construction.H C.construction.s)

lemma explicit_n_lower {D : ℕ} (C : ExplicitShellConstruction D) (hD : 200 ≤ D) :
    D ^ (D ^ 10) ≤ explicitN C := by
  have hpoly : D ^ 10 * D ^ 2 + 1 = D ^ 12 + 1 := by ring
  have hlower := embeddedCell_card_lower_bound (m := D) (d := D ^ 10) (R := C.R)
    (q := C.q) (ℓ := 32 * D ^ 8) (by omega) C.construction.H C.construction.s
    C.sphere_lower C.construction.card_lower
  rw [hpoly] at hlower
  change (((2 * D + 1) ^ (D ^ 10) : ℕ) : ℝ) /
      (2 * (C.q : ℝ) ^ (32 * D ^ 8) * ((D ^ 12 + 1 : ℕ) : ℝ)) ≤
    (explicitA C).card at hlower
  have hboxNat := explicit_box_lower (q := C.q) hD C.q_upper
  have hboxReal : ((2 * D ^ (D ^ 10) * C.q ^ (32 * D ^ 8) * (D ^ 12 + 1) : ℕ) : ℝ) ≤
      (((2 * D + 1) ^ (D ^ 10) : ℕ) : ℝ) := by exact_mod_cast hboxNat
  have hqpos : 0 < C.q := by have := C.q_lower; omega
  have hden : (0 : ℝ) < 2 * (C.q : ℝ) ^ (32 * D ^ 8) * ((D ^ 12 + 1 : ℕ) : ℝ) := by
    positivity
  have hDdiv : ((D ^ (D ^ 10) : ℕ) : ℝ) ≤
      (((2 * D + 1) ^ (D ^ 10) : ℕ) : ℝ) /
        (2 * (C.q : ℝ) ^ (32 * D ^ 8) * ((D ^ 12 + 1 : ℕ) : ℝ)) := by
    apply (le_div_iff₀ hden).2
    push_cast at hboxReal ⊢
    nlinarith
  have hfinal := hDdiv.trans hlower
  exact_mod_cast hfinal

lemma explicitN_le_box {D : ℕ} (C : ExplicitShellConstruction D) (hD : 0 < D) :
    explicitN C ≤ (2 * D + 1) ^ (D ^ 10) := by
  rw [explicitA_card C hD]
  calc
    (explicitVectorCell C).card ≤ (sphere D (D ^ 10) C.R).card := by
      apply Finset.card_le_card
      exact Finset.filter_subset _ _
    _ ≤ (box D (D ^ 10)).card := by
      apply Finset.card_le_card
      exact Finset.filter_subset _ _
    _ = (2 * D + 1) ^ (D ^ 10) := card_box D (D ^ 10)

lemma explicitN_le_D_sq_pow {D : ℕ} (C : ExplicitShellConstruction D) (hD : 200 ≤ D) :
    explicitN C ≤ (D ^ 2) ^ (D ^ 10) := by
  calc
    explicitN C ≤ (2 * D + 1) ^ (D ^ 10) := explicitN_le_box C (by omega)
    _ ≤ (D ^ 2) ^ (D ^ 10) := Nat.pow_le_pow_left (by nlinarith) _

lemma explicit_sumset_card_le_mul {D : ℕ} (C : ExplicitShellConstruction D) (hD : 200 ≤ D) :
    (explicitA C + explicitA C).card ≤ 5 ^ (D ^ 10) * explicitN C := by
  calc
    (explicitA C + explicitA C).card ≤ (4 * D + 1) ^ (D ^ 10) := explicit_sumset_card_le C
    _ ≤ (5 * D) ^ (D ^ 10) := Nat.pow_le_pow_left (by omega) _
    _ = 5 ^ (D ^ 10) * D ^ (D ^ 10) := by rw [mul_pow]
    _ ≤ 5 ^ (D ^ 10) * explicitN C := Nat.mul_le_mul_left _ (explicit_n_lower C hD)

lemma explicit_sphere_pos {D : ℕ} (C : ExplicitShellConstruction D) (hD : 200 ≤ D) :
    0 < explicitSphereN C := by
  have hboxpos : 0 < (box D (D ^ 10)).card := by rw [card_box]; positivity
  have hfrac : (0 : ℝ) < ((box D (D ^ 10)).card : ℝ) / (D ^ 10 * D ^ 2 + 1 : ℕ) :=
    div_pos (by exact_mod_cast hboxpos) (by positivity)
  have hN : (0 : ℝ) < (sphere D (D ^ 10) C.R).card :=
    lt_of_lt_of_le hfrac C.sphere_lower
  exact_mod_cast hN

lemma explicitA_threeAP {D : ℕ} (C : ExplicitShellConstruction D) {x z u : ℤ}
    (hx : x ∈ explicitA C) (hz : z ∈ explicitA C) (hu : u ∈ explicitA C)
    (he : x + z = 2 * u) : x = u ∧ u = z := by
  exact C.construction.ap_embeddedCell x z u hx hz hu he

lemma explicitS_threeAP {D : ℕ} (C : ExplicitShellConstruction D) {x z u : ℤ}
    (hx : x ∈ explicitS C) (hz : z ∈ explicitS C) (hu : u ∈ explicitS C)
    (he : x + z = 2 * u) : x = u ∧ u = z := by
  exact C.construction.ap_embeddedSums x z u hx hz hu he

lemma explicitS_subset_sumset {D : ℕ} (C : ExplicitShellConstruction D) :
    explicitS C ⊆ explicitA C + explicitA C := by
  simpa [explicitS, explicitA, explicitVectorCell] using
    (embeddedShellSums_subset_embeddedCell_add D
      (cell (sphere D (D ^ 10) C.R) (syndromeInt C.construction.H) C.construction.s)
      C.R (D ^ 8))

lemma explicit_Q_div_sphereN_le {D : ℕ} (C : ExplicitShellConstruction D) (hD : 200 ≤ D) :
    (explicitQ C : ℝ) / (explicitSphereN C : ℝ) ≤ 1 / (D : ℝ) := by
  have hDpos : 0 < D := by omega
  have hpoly : D ^ 10 * D ^ 2 + 1 = D ^ 12 + 1 := by ring
  have hsphere := C.sphere_lower
  rw [card_box, hpoly] at hsphere
  have hboxNat := explicit_box_lower (q := C.q) hD C.q_upper
  have hboxReal : ((2 * D ^ (D ^ 10) * C.q ^ (32 * D ^ 8) * (D ^ 12 + 1) : ℕ) : ℝ) ≤
      (((2 * D + 1) ^ (D ^ 10) : ℕ) : ℝ) := by exact_mod_cast hboxNat
  have hBpos : (0 : ℝ) < (((2 * D + 1) ^ (D ^ 10) : ℕ) : ℝ) := by positivity
  have hKpos : (0 : ℝ) < ((D ^ 12 + 1 : ℕ) : ℝ) := by positivity
  have hNpos : (0 : ℝ) < (explicitSphereN C : ℝ) := by
    exact_mod_cast explicit_sphere_pos C hD
  have hdiv : ((C.q ^ (32 * D ^ 8) : ℕ) : ℝ) / (explicitSphereN C : ℝ) ≤
      ((C.q ^ (32 * D ^ 8) : ℕ) : ℝ) /
        ((((2 * D + 1) ^ (D ^ 10) : ℕ) : ℝ) / ((D ^ 12 + 1 : ℕ) : ℝ)) :=
    div_le_div_of_nonneg_left (by positivity) (div_pos hBpos hKpos) hsphere
  have hsecond : ((C.q ^ (32 * D ^ 8) : ℕ) : ℝ) /
      ((((2 * D + 1) ^ (D ^ 10) : ℕ) : ℝ) / ((D ^ 12 + 1 : ℕ) : ℝ)) ≤
        1 / (2 * (D : ℝ) ^ (D ^ 10)) := by
    rw [show ((C.q ^ (32 * D ^ 8) : ℕ) : ℝ) /
        ((((2 * D + 1) ^ (D ^ 10) : ℕ) : ℝ) / ((D ^ 12 + 1 : ℕ) : ℝ)) =
        ((C.q ^ (32 * D ^ 8) : ℕ) : ℝ) * ((D ^ 12 + 1 : ℕ) : ℝ) /
          (((2 * D + 1) ^ (D ^ 10) : ℕ) : ℝ) by field_simp]
    apply (div_le_iff₀ hBpos).2
    rw [one_div_mul_eq_div]
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (D : ℝ) ^ (D ^ 10))).2
    push_cast at hboxReal ⊢
    nlinarith
  have hDpowNat : D ≤ 2 * D ^ (D ^ 10) := by
    have h := Nat.le_pow (a := D) (b := D ^ 10) (by positivity)
    omega
  have hDpowReal : (D : ℝ) ≤ 2 * (D : ℝ) ^ (D ^ 10) := by exact_mod_cast hDpowNat
  have hthird : 1 / (2 * (D : ℝ) ^ (D ^ 10)) ≤ 1 / (D : ℝ) :=
    one_div_le_one_div_of_le (by exact_mod_cast hDpos) hDpowReal
  exact hdiv.trans (hsecond.trans hthird)

def explicitBadCoefficient {D : ℕ} (C : ExplicitShellConstruction D) : ℝ :=
  8 * (4 * ((D ^ 10 : ℕ) : ℝ) * (D : ℝ) ^ 4 / ((D ^ 8 : ℕ) : ℝ) ^ 2 +
    (C.q : ℝ) ^ (32 * D ^ 8) / (explicitSphereN C : ℝ))

lemma explicit_mass_bounds {D : ℕ} (C : ExplicitShellConstruction D) (hD : 200 ≤ D) :
    1 - explicitBadCoefficient C ≤
      (integerWeightedMass (explicitA C) (explicitS C) : ℝ) / (explicitN C : ℝ) ^ 2 ∧
    (integerWeightedMass (explicitA C) (explicitS C) : ℝ) / (explicitN C : ℝ) ^ 2 ≤ 1 := by
  have hnNat : 0 < explicitN C :=
    lt_of_lt_of_le (by positivity : 0 < D ^ (D ^ 10)) (explicit_n_lower C hD)
  have hn : 0 < (embeddedCell D (explicitVectorCell C)).card := by
    simpa [explicitN, explicitA] using hnNat
  have h := finiteShellConstruction_mass_bounds C.construction (by omega) hn
  simpa [explicitBadCoefficient, explicitN, explicitA, explicitS, explicitVectorCell,
    explicitSphereN] using h

lemma explicit_eta {D : ℕ} (hD : 0 < D) :
    4 * ((D ^ 10 : ℕ) : ℝ) * (D : ℝ) ^ 4 / ((D ^ 8 : ℕ) : ℝ) ^ 2 =
      4 / (D : ℝ) ^ 2 := by
  have hD8 : ((D ^ 8 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp
  push_cast
  ring

lemma explicitBadCoefficient_le {D : ℕ} (C : ExplicitShellConstruction D) (hD : 200 ≤ D) :
    explicitBadCoefficient C ≤ 8 * (4 / (D : ℝ) ^ 2 + 1 / (D : ℝ)) := by
  have hQ : (C.q : ℝ) ^ (32 * D ^ 8) / (explicitSphereN C : ℝ) ≤ 1 / (D : ℝ) := by
    simpa only [explicitQ, Nat.cast_pow] using explicit_Q_div_sphereN_le C hD
  rw [explicitBadCoefficient, explicit_eta (by omega)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 8)
  exact add_le_add le_rfl hQ

lemma explicit_mass_lower_simple {D : ℕ} (C : ExplicitShellConstruction D) (hD : 200 ≤ D) :
    1 - 8 * (4 / (D : ℝ) ^ 2 + 1 / (D : ℝ)) ≤
      (integerWeightedMass (explicitA C) (explicitS C) : ℝ) / (explicitN C : ℝ) ^ 2 := by
  have h := (explicit_mass_bounds C hD).1
  have hc := explicitBadCoefficient_le C hD
  linarith

end

end KiwiLean.S0282
