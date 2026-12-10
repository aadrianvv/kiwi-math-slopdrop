module

public import KiwiLean.Wave56_7Interlace

import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Partial fractions for a symmetric quotient of equal degree

The polynomial part is the leading-coefficient ratio. At the remaining
simple poles the two residues in each reflected pair are negatives, so a
pair contributes a single fraction in the squared coordinate.
-/

@[expose] public section
namespace KiwiLean.Wave56_7

open Finset Polynomial

private theorem mirroredRoots_image_neg_even (s : Finset ℝ) (hasZero : Bool) :
    (mirroredRoots s hasZero).image (fun x => -x) = mirroredRoots s hasZero := by
  cases hasZero <;> simp [mirroredRoots, image_union, image_image, union_comm]

private theorem pos_mem_mirroredRoots {s : Finset ℝ} {hasZero : Bool} {p : ℝ} (hp : p ∈ s) :
    p ∈ mirroredRoots s hasZero := mem_union_left _ (mem_union_left _ hp)

private theorem neg_mem_mirroredRoots {s : Finset ℝ} {hasZero : Bool} {p : ℝ} (hp : p ∈ s) :
    -p ∈ mirroredRoots s hasZero :=
  mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hp))

private theorem residue_neg_of_same_parity (s : Finset ℝ) (hasZero : Bool) (c : ℝ)
    (G : ℝ[X])
    (hpar : ∀ x, G.eval (-x) = (-1 : ℝ)^(mirroredRoots s hasZero).card * G.eval x)
    {p : ℝ} (hp : p ∈ s) :
    residueWeight (mirroredRoots s hasZero) id c G (-p) =
      -residueWeight (mirroredRoots s hasZero) id c G p := by
  let S := mirroredRoots s hasZero
  have hpS : p ∈ S := pos_mem_mirroredRoots hp
  have herase : (S.erase p).image (fun x => -x) = S.erase (-p) := by
    rw [image_erase neg_injective, mirroredRoots_image_neg_even s hasZero]
  have hweight : Lagrange.nodalWeight S id (-p) =
      (-1 : ℝ)^(S.card-1) * Lagrange.nodalWeight S id p := by
    simp only [Lagrange.nodalWeight, id_eq]
    rw [← herase, prod_image (fun _ _ _ _ he => neg_injective he)]
    have hpoint (q : ℝ) : (-p-(-q))⁻¹ = (-1:ℝ)*(p-q)⁻¹ := by
      rw [show -p-(-q) = -(p-q) by ring, inv_neg, neg_one_mul]
    simp_rw [hpoint, prod_mul_distrib, prod_const, card_erase_of_mem hpS]
  have hcard : 0 < S.card := card_pos.mpr ⟨p, hpS⟩
  have hsign : (-1 : ℝ)^S.card * (-1 : ℝ)^(S.card-1) = -1 := by
    rw [← pow_add, (show Odd (S.card+(S.card-1)) from ⟨S.card-1, by omega⟩).neg_one_pow]
  change residueWeight S id c G (-p) = -residueWeight S id c G p
  have hparp : G.eval (-p) = (-1 : ℝ)^S.card * G.eval p := hpar p
  simp only [residueWeight, id_eq, hparp, hweight]
  rw [mul_mul_mul_comm, hsign, neg_one_mul, neg_div]

/-- The residue in the squared coordinate, attached to the positive pole. -/
noncomputable def evenResidue (s : Finset ℝ) (hasZero : Bool) (c : ℝ)
    (G : ℝ[X]) (p : ℝ) : ℝ :=
  (2*p) * residueWeight (mirroredRoots s hasZero) id c G p

/-- At a positive pole the squared-coordinate residue has the same sign as
the product of the numerator and the denominator derivative. -/
theorem evenResidue_pos (s : Finset ℝ) (hasZero : Bool) (c : ℝ) (G : ℝ[X])
    {p : ℝ} (hp : p ∈ s) (hp0 : 0 < p)
    (hsgn : 0 < G.eval p * (C c * Lagrange.nodal (mirroredRoots s hasZero) id).derivative.eval p) :
    0 < evenResidue s hasZero c G p := by
  let S := mirroredRoots s hasZero
  have hpS : p ∈ S := pos_mem_mirroredRoots hp
  let F := C c * Lagrange.nodal S id
  have he : residueWeight S id c G p = G.eval p / F.derivative.eval p := by
    unfold F
    rw [residueWeight, Lagrange.nodalWeight_eq_eval_derivative_nodal hpS, derivative_mul]
    simp only [id_eq, derivative_C, zero_mul, zero_add, eval_mul, eval_C, div_eq_mul_inv,
      mul_inv_rev]
    ac_rfl
  change 0 < (2*p) * residueWeight S id c G p
  rw [he]
  have hsgn' : 0 < G.eval p * F.derivative.eval p := hsgn
  rcases mul_pos_iff.mp hsgn' with ⟨hG, hF⟩ | ⟨hG, hF⟩
  · exact mul_pos (mul_pos two_pos hp0) (div_pos hG hF)
  · exact mul_pos (mul_pos two_pos hp0) (div_pos_of_neg_of_neg hG hF)

/-- Subtract the top coefficient ratio and pair the two fractions at each
positive and negative pole. The possible central pole has zero residue. -/
theorem eval_div_mirrored_eq_const_add_square_residues
    (s : Finset ℝ) (hs : ∀ p ∈ s, 0 < p) (hasZero : Bool) {c : ℝ} (hc : c ≠ 0)
    (G : ℝ[X]) (hN : 0 < (mirroredRoots s hasZero).card)
    (hdeg : G.natDegree ≤ (mirroredRoots s hasZero).card)
    (hpar : ∀ x, G.eval (-x) = (-1 : ℝ)^(mirroredRoots s hasZero).card * G.eval x)
    {x : ℝ} (hx : ∀ p ∈ mirroredRoots s hasZero, x ≠ p) :
    G.eval x / (C c * Lagrange.nodal (mirroredRoots s hasZero) id).eval x =
      G.coeff (mirroredRoots s hasZero).card / c +
        ∑ p ∈ s, evenResidue s hasZero c G p / (x^2-p^2) := by
  let S := mirroredRoots s hasZero
  let F : ℝ[X] := C c * Lagrange.nodal S id
  let k := G.coeff S.card / c
  let R := G - C k * F
  have hFdeg : F.natDegree = S.card := by
    rw [natDegree_C_mul hc, Lagrange.natDegree_nodal]
  have hFc : F.coeff S.card = c := by
    rw [show F = C c * Lagrange.nodal S id from rfl, coeff_C_mul,
      ← Lagrange.natDegree_nodal (s := S) (v := id), coeff_natDegree,
      (Lagrange.nodal_monic (s := S) (v := id)).leadingCoeff, mul_one]
  have hRdeg : R.natDegree < S.card := by
    have hle : R.natDegree ≤ S.card := by
      simpa only [max_self] using (natDegree_sub_le_of_le
        (show G.natDegree ≤ S.card from hdeg) ((natDegree_C_mul_le k F).trans hFdeg.le))
    have hcoeff : R.coeff S.card = 0 := by
      change (G - C (G.coeff S.card / c) * F).coeff S.card = 0
      rw [coeff_sub, coeff_C_mul, hFc, div_mul_cancel₀ _ hc, sub_self]
    apply lt_of_le_of_ne hle
    intro h
    have hzero : R = 0 := by
      apply leadingCoeff_eq_zero.mp
      rw [leadingCoeff, h, hcoeff]
    rw [hzero, natDegree_zero] at h
    exact hN.ne' h.symm
  have hFnz : F.eval x ≠ 0 := by
    change (C c * Lagrange.nodal S id).eval x ≠ 0
    rw [eval_mul, eval_C]
    exact mul_ne_zero hc (Lagrange.eval_nodal_not_at_node hx)
  have hweight (p : ℝ) (hp : p ∈ S) :
      residueWeight S id c R p = residueWeight S id c G p := by
    have hz : F.eval p = 0 := by
      change (C c * Lagrange.nodal S id).eval p = 0
      have he : (Lagrange.nodal S id).eval p = 0 :=
        Lagrange.eval_nodal_at_node (s := S) (v := id) hp
      rw [eval_mul, he, mul_zero]
    simp only [residueWeight, R, eval_sub, eval_mul, eval_C, id_eq, hz, mul_zero, sub_zero]
  have hfrac := eval_div_nodal_eq_sum_residues S id c R Function.injective_id.injOn hRdeg hx
  have hsplit : G.eval x / F.eval x = k + R.eval x / F.eval x := by
    simp only [R, eval_sub, eval_mul, eval_C, sub_div, mul_div_cancel_right₀ _ hFnz]
    ring
  change G.eval x / F.eval x = k + _
  rw [hsplit, hfrac]
  congr 1
  rw [sum_congr rfl (fun p hp => congrArg (fun y => y / (x-id p)) (hweight p hp)),
    sum_mirroredRoots s hs hasZero]
  have hcentral : (if hasZero then residueWeight S id c G 0 / (x-id 0) else 0) = 0 := by
    cases hasZero with
    | false => rfl
    | true =>
      have hodd : Odd (mirroredRoots s true).card := by
        rw [mirroredRoots_card s hs true]
        exact ⟨s.card, rfl⟩
      have h0 := hpar 0
      rw [neg_zero, hodd.neg_one_pow, neg_one_mul] at h0
      have hz : G.eval 0 = 0 := by linarith only [h0]
      simp [residueWeight, hz]
  rw [hcentral, zero_add]
  apply sum_congr rfl
  intro p hp
  have hxp : x-p ≠ 0 := sub_ne_zero.mpr (hx p (pos_mem_mirroredRoots hp))
  have hxn : x+p ≠ 0 := by
    simpa only [sub_neg_eq_add] using sub_ne_zero.mpr (hx (-p) (neg_mem_mirroredRoots hp))
  have hsq : x^2-p^2 = (x-p)*(x+p) := by ring
  rw [residue_neg_of_same_parity s hasZero c G hpar hp, hsq]
  simp only [id_eq, sub_neg_eq_add, evenResidue]
  field_simp
  ring

#print axioms evenResidue_pos
#print axioms eval_div_mirrored_eq_const_add_square_residues

end KiwiLean.Wave56_7
