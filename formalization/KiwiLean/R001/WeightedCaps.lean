import KiwiLean.R001.CapSigns

/-! The two cap residue formulas describe the actual highest fluctuating
coefficients of the counts after adding R001's cube fibers. -/

namespace KiwiLean.R001
open KiwiLean.Wave3_7
open Finset Polynomial
open scoped BigOperators

private noncomputable def primitivePoly (n : ℕ) (P : ℚ) : ℚ[X] :=
  ∑ j ∈ range (n+1), C ((preHilbertPoly ℚ n 0).coeff j * P^j / (j+1)) *
    Polynomial.bernoulli (j+1)

private theorem eval_primitivePoly (n : ℕ) (P x : ℚ) :
    (primitivePoly n P).eval x = primitiveValue n P x := by
  simp only [primitivePoly, primitiveValue, eval_finsetSum, eval_mul, eval_C]

private noncomputable def upperPoly (n p U : ℕ) : ℚ[X] :=
  (primitivePoly n ((p : ℚ)*U)).comp (1 + C ((p : ℚ)⁻¹) * X)

private theorem eval_upperPoly (n p U k : ℕ) :
    (upperPoly n p U).eval (k : ℚ) =
      primitiveValue n ((p : ℚ)*U) (1+(k:ℚ)/p) := by
  simp only [upperPoly, eval_comp, eval_add, eval_one, eval_mul, eval_C, eval_X, eval_primitivePoly]
  rw [div_eq_mul_inv, mul_comm ((p : ℚ)⁻¹)]

private theorem weighted_given (n i a p U : ℕ) [NeZero p] (ha : 0 < a) (hU : 0 < U)
    (Q : ℚ[X]) (r : ZMod p → ℚ) (w : ℕ)
    (hb : ∀ k, (Nat.card (Cap (n+1) a p U k) : ℚ) = Q.eval (k : ℚ) + r (k : ZMod p)) :
    ∃ S : ℚ[X], ∃ E : ℕ → ℚ[X],
      (∀ k, E (k+p)=E k) ∧ (∀ k j, i < j → (E k).coeff j = 0) ∧
      (∀ k, (E k).coeff i = r (k : ZMod p)) ∧
      ∀ k, (Nat.card (Wedge (n+1) a p U k (fun _ : Fin i ↦ 1) (fun _ ↦ w)) : ℚ) =
        S.eval (k : ℚ) + (E k).eval (k : ℚ) := by
  have hr (k : ℕ) : r ((↑(k+p)) : ZMod p) = r (k : ZMod p) := by simp [Nat.cast_add]
  simpa using wedge_given_cap (n+1) a p U ha (NeZero.pos p) hU Q
    (fun k ↦ r (k : ZMod p)) hr hb i (fun _ ↦ 1) (fun _ ↦ w)

/-- The plus-cap cube fibers have exactly the desired top residue and no
fluctuations of higher degree. -/
theorem weightedPlus_split (n i p U : ℕ) [NeZero p] (hU : 0 < U) (w : ℕ := U) :
    ∃ S : ℚ[X], ∃ E : ℕ → ℚ[X],
      (∀ k, E (k+p)=E k) ∧ (∀ k j, i < j → (E k).coeff j = 0) ∧
      (∀ k, (E k).coeff i = plusCapResidue n U (k : ZMod p)) ∧
      ∀ k, (Nat.card (Wedge (n+1) 1 p U k (fun _ : Fin i ↦ 1) (fun _ ↦ w)) : ℚ) =
        S.eval (k : ℚ) + (E k).eval (k : ℚ) := by
  apply weighted_given n i 1 p U (by decide) hU (upperPoly (n+1) p U) (plusCapResidue n U) w
  intro k
  rw [positive_cap_formula (n+1) p U k (NeZero.pos p) hU, eval_upperPoly]
  simp only [plusCapResidue, capResiduePlus, ZMod.val_natCast, sub_eq_add_neg]

private noncomputable def hostPoly (n U : ℕ) : ℚ[X] :=
  (preHilbertPoly ℚ (n+2) 0).comp (C (U : ℚ) * X)

private theorem eval_hostPoly (n U k : ℕ) :
    (hostPoly n U).eval (k : ℚ) = ((U*k+(n+2)).choose (n+2) : ℚ) := by
  simp only [hostPoly, eval_comp, eval_mul, eval_C, eval_X]
  rw [← Nat.cast_mul, preHilbertPoly_eq_choose_add_sub ℚ (n+2) (Nat.zero_le _), Nat.sub_zero]

/-- Exactly the same cube-fiber machinery applies to the minus cap: the
height-slope is a multiple of p, and the width at the rational apex is one. -/
theorem weightedMinus_split (n i p U : ℕ) [NeZero p] (hU : 0 < U) (hP : 2 ≤ p*U) (w : ℕ := U) :
    ∃ S : ℚ[X], ∃ E : ℕ → ℚ[X],
      (∀ k, E (k+p)=E k) ∧ (∀ k j, i < j → (E k).coeff j = 0) ∧
      (∀ k, (E k).coeff i = minusCapResidue n U (k : ZMod p)) ∧
      ∀ k, (Nat.card (Wedge (n+1) (p*U-1) p U k (fun _ : Fin i ↦ 1) (fun _ ↦ w)) : ℚ) =
        S.eval (k : ℚ) + (E k).eval (k : ℚ) := by
  apply weighted_given n i (p*U-1) p U (by omega) hU
    (hostPoly n U + upperPoly n p U - upperPoly (n+1) p U) (minusCapResidue n U) w
  intro k
  rw [complementary_cap_formula n p U k (NeZero.pos p) hU hP]
  simp only [eval_sub, eval_add, eval_hostPoly, eval_upperPoly, minusCapResidue,
    capResidueMinus, ZMod.val_natCast]

/-- Dilation by a unit representative implements the residue permutation
by an actual positive integer dilation, with the expected degree factor. -/
theorem weightedCapTwist_split (n i p U : ℕ) [NeZero p] (hp : 2 ≤ p) (hU : 0 < U)
    (b : Bool) (u : (ZMod p)ˣ) (w : ℕ := U) :
    ∃ a : ℕ, 0 < a ∧ (a : ZMod p) = (u : ZMod p) ∧
    ∃ S : ℚ[X], ∃ E : ℕ → ℚ[X],
      (∀ k, E (k+p)=E k) ∧ (∀ k j, i < j → (E k).coeff j = 0) ∧
      (∀ k, (E k).coeff i = (a : ℚ)^i *
        (if b then minusCapResidue n U else plusCapResidue n U) ((u : ZMod p) * (k : ZMod p))) ∧
      ∀ k, (Nat.card (Wedge (n+1) (if b then p*U-1 else 1) p U (a*k)
        (fun _ : Fin i ↦ 1) (fun _ ↦ w)) : ℚ) = S.eval (k : ℚ) + (E k).eval (k : ℚ) := by
  let a := (u : ZMod p).val
  have ha : (a : ZMod p) = (u : ZMod p) := ZMod.natCast_zmod_val _
  have ha0 : 0 < a := by
    have h : (u : ZMod p) ≠ 0 := by
      have : Fact (1 < p) := ⟨by omega⟩
      exact Units.ne_zero u
    by_contra! hle
    apply h
    simpa [Nat.eq_zero_of_le_zero hle] using ha.symm
  have hP : 2 ≤ p*U := hp.trans (Nat.le_mul_of_pos_right _ hU)
  let r : ZMod p → ℚ := if b then minusCapResidue n U else plusCapResidue n U
  obtain ⟨S,E,hep,hez,hec,hew⟩ :
      ∃ S : ℚ[X], ∃ E : ℕ → ℚ[X],
        (∀ k, E (k+p)=E k) ∧ (∀ k j, i < j → (E k).coeff j = 0) ∧
        (∀ k, (E k).coeff i = r (k : ZMod p)) ∧
        ∀ k, (Nat.card (Wedge (n+1) (if b then p*U-1 else 1) p U k
          (fun _ : Fin i ↦ 1) (fun _ ↦ w)) : ℚ) =
          S.eval (k : ℚ) + (E k).eval (k : ℚ) := by
    cases b
    · exact weightedPlus_split n i p U hU w
    · exact weightedMinus_split n i p U hU hP w
  let T := C (a : ℚ) * X
  refine ⟨a,ha0,ha,S.comp T,(fun k ↦ (E (a*k)).comp T),?_,?_,?_,?_⟩
  · intro k
    have hh := (show Function.Periodic E p from hep).nsmul a (a*k)
    rw [nsmul_eq_mul] at hh
    change (E (a*(k+p))).comp T = (E (a*k)).comp T
    rw [Nat.mul_add, show E (a*k+a*p) = E (a*k) from hh]
  · intro k j hj
    dsimp only [T]
    rw [comp_C_mul_X_coeff, hez _ _ hj, zero_mul]
  · intro k
    dsimp only [T]
    rw [comp_C_mul_X_coeff, hec, Nat.cast_mul, ha, mul_comm]
  · intro k
    simpa only [T, eval_comp, eval_mul, eval_C, eval_X, Nat.cast_mul] using hew (a*k)

#print axioms weightedCapTwist_split
#print axioms weightedPlus_split
#print axioms weightedMinus_split
end KiwiLean.R001
