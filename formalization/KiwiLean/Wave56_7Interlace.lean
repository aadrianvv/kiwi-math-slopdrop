module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Basic.Real.Basic
public import KiwiLean.Wave56_7Ratios
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Partial fractions and positive residues for strictly interlaced polynomials. -/

@[expose] public section
namespace KiwiLean.Wave56_7

open Finset Polynomial

/-- Residue at a simple pole of the quotient by a scaled nodal polynomial. -/
noncomputable def residueWeight {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℝ)
    (c : ℝ) (Q : ℝ[X]) (i : ι) : ℝ :=
  Q.eval (a i) * Lagrange.nodalWeight s a i / c

/-- The partial fractions of a polynomial with smaller degree than the simple-pole denominator. -/
theorem eval_div_nodal_eq_sum_residues {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℝ)
    (c : ℝ) (Q : ℝ[X]) (ha : Set.InjOn a (s : Set ι)) (hdeg : Q.natDegree < s.card)
    {x : ℝ} (hx : ∀ i ∈ s, x ≠ a i) :
    Q.eval x / (C c * Lagrange.nodal s a).eval x =
      ∑ i ∈ s, residueWeight s a c Q i / (x - a i) := by
  have hdegree : Q.degree < (s.card : WithBot ℕ) := Polynomial.degree_le_natDegree.trans_lt (by
    exact_mod_cast hdeg)
  have hpoly := Lagrange.eq_interpolate ha hdegree
  have he : Q.eval x = (Lagrange.nodal s a).eval x *
      ∑ i ∈ s, Lagrange.nodalWeight s a i * (x-a i)⁻¹ * Q.eval (a i) :=
    (congrArg (Polynomial.eval x) hpoly).trans (Lagrange.eval_interpolate_not_at_node _ hx)
  calc
    _ = (∑ i ∈ s, Lagrange.nodalWeight s a i * (x-a i)⁻¹ * Q.eval (a i))/c := by
      rw [eval_mul, eval_C, he, mul_comm c, mul_div_mul_left _ _ (Lagrange.eval_nodal_not_at_node hx)]
    _ = _ := by
      rw [sum_div]
      apply sum_congr rfl
      intro i _
      simp only [residueWeight, div_eq_mul_inv]
      ring

/-- The total residue is the top possible numerator coefficient divided by
the denominator's leading coefficient. -/
theorem sum_residueWeight {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℝ)
    (c : ℝ) (Q : ℝ[X]) (ha : Set.InjOn a (s : Set ι)) (hdeg : Q.natDegree < s.card) :
    (∑ i ∈ s, residueWeight s a c Q i) = Q.coeff (s.card-1)/c := by
  have hdegree : Q.degree < (s.card : WithBot ℕ) := Polynomial.degree_le_natDegree.trans_lt (by
    exact_mod_cast hdeg)
  have hc : Q.coeff (s.card-1) = ∑ i ∈ s, Q.eval (a i) * Lagrange.nodalWeight s a i := by
    conv_lhs => rw [Lagrange.eq_interpolate ha hdegree]
    rw [Lagrange.interpolate_apply, finsetSum_coeff]
    apply sum_congr rfl
    intro i hi
    rw [coeff_C_mul, ← Lagrange.natDegree_basis ha hi]
    change Q.eval (a i) * (Lagrange.basis s a i).leadingCoeff = _
    rw [Lagrange.leadingCoeff_basis ha hi, ← prod_inv_distrib]
    rfl
  simp only [residueWeight, ← sum_div, hc]

/-- Strict interlacing for an increasing list of simple poles. -/
def StrictInterlacing {n : ℕ} (a : Fin (n+1) → ℝ) (b : Fin n → ℝ) : Prop :=
  StrictMono a ∧ ∀ i, a i.castSucc < b i ∧ b i < a i.succ

theorem StrictInterlacing.strictMono_right {n : ℕ} {a : Fin (n+1) → ℝ} {b : Fin n → ℝ}
    (h : StrictInterlacing a b) : StrictMono b := by
  intro i j hij
  have hij' : i.succ ≤ j.castSucc := (Fin.castSucc_lt_iff_succ_le).mp (by simpa using hij)
  exact ((h.2 i).2.trans_le (h.1.monotone hij')).trans (h.2 j).1

private theorem interlacing_ratio_pos {n : ℕ} {a : Fin (n+1) → ℝ} {b : Fin n → ℝ}
    (h : StrictInterlacing a b) (i : Fin (n+1)) (j : Fin n) :
    0 < (a i - b j)/(a i - a (i.succAbove j)) := by
  by_cases hj : j.castSucc < i
  · rw [Fin.succAbove_of_castSucc_lt _ _ hj]
    exact div_pos (sub_pos.mpr ((h.2 j).2.trans_le (h.1.monotone (Fin.castSucc_lt_iff_succ_le.mp hj))))
      (sub_pos.mpr (h.1 hj))
  · have hj' := le_of_not_gt hj
    rw [Fin.succAbove_of_le_castSucc _ _ hj']
    exact div_pos_of_neg_of_neg (sub_neg.mpr ((h.1.monotone hj').trans_lt (h.2 j).1))
      (sub_neg.mpr (h.1 (Fin.le_castSucc_iff.mp hj')))

private theorem erase_eq_succAbove_image {n : ℕ} (i : Fin (n+1)) :
    (univ : Finset (Fin (n+1))).erase i = (univ : Finset (Fin n)).image i.succAbove := by
  ext j
  simp

/-- For strictly interlaced factorizations with positive leading coefficients,
the simple-pole partial fractions have positive residues. -/
theorem residueWeight_pos {n : ℕ} {a : Fin (n+1) → ℝ} {b : Fin n → ℝ} {c e : ℝ}
    (h : StrictInterlacing a b) (hc : 0 < c) (he : 0 < e) (i : Fin (n+1)) :
    0 < residueWeight univ a c (C e * Lagrange.nodal univ b) i := by
  unfold residueWeight Lagrange.nodalWeight
  rw [eval_mul, eval_C, Lagrange.eval_nodal, erase_eq_succAbove_image i,
    prod_image (fun _ _ _ _ heq => Fin.succAbove_right_injective heq), mul_assoc,
    ← prod_mul_distrib]
  apply div_pos (mul_pos he (prod_pos ?_)) hc
  intro j _
  rw [← div_eq_mul_inv]
  exact interlacing_ratio_pos h i j

#print axioms eval_div_nodal_eq_sum_residues
#print axioms sum_residueWeight
#print axioms residueWeight_pos


section Symmetry

/-- Reconstruct the symmetric pole set from its positive poles and optional zero. -/
noncomputable def mirroredRoots (s : Finset ℝ) (hasZero : Bool) : Finset ℝ :=
  s ∪ s.image (fun x => -x) ∪ (if hasZero then {0} else ∅)

private theorem disjoint_pos_neg (s : Finset ℝ) (hs : ∀ p ∈ s, 0 < p) :
    Disjoint s (s.image fun x => -x) := by
  refine disjoint_left.mpr fun p hp hp' => ?_
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hp'
  exact (neg_neg_of_pos (hs q hq)).not_gt (hs (-q) hp)

private theorem zero_not_mem_nonzeroPairs (s : Finset ℝ) (hs : ∀ p ∈ s, 0 < p) :
    0 ∉ s ∪ s.image (fun x => -x) := by
  intro h
  rcases mem_union.mp h with hz | hz
  · exact (lt_irrefl 0) (hs 0 hz)
  · obtain ⟨p,hp,he⟩ := mem_image.mp hz
    exact ((neg_neg_of_pos (hs p hp)).ne) he

private theorem disjoint_center (s : Finset ℝ) (hs : ∀ p ∈ s, 0 < p) (hasZero : Bool) :
    Disjoint (s ∪ s.image fun x => -x) (if hasZero then {0} else ∅) := by
  cases hasZero <;> simp [zero_not_mem_nonzeroPairs s hs]

theorem mirroredRoots_card (s : Finset ℝ) (hs : ∀ p ∈ s, 0 < p) (hasZero : Bool) :
    (mirroredRoots s hasZero).card = 2*s.card + (if hasZero then 1 else 0) := by
  rw [mirroredRoots, card_union_of_disjoint (disjoint_center s hs hasZero),
    card_union_of_disjoint (disjoint_pos_neg s hs), card_image_of_injective _ neg_injective, two_mul]
  cases hasZero <;> simp

theorem sum_mirroredRoots (s : Finset ℝ) (hs : ∀ p ∈ s, 0 < p) (hasZero : Bool) (f : ℝ → ℝ) :
    (∑ p ∈ mirroredRoots s hasZero, f p) =
      (if hasZero then f 0 else 0) + ∑ p ∈ s, (f p+f (-p)) := by
  rw [mirroredRoots, sum_union (disjoint_center s hs hasZero),
    sum_union (disjoint_pos_neg s hs), sum_image (fun _ _ _ _ he => neg_injective he), sum_add_distrib]
  cases hasZero <;> simp [add_comm]

theorem prod_mirroredRoots_sub (s : Finset ℝ) (hs : ∀ p ∈ s, 0 < p) (hasZero : Bool) (x : ℝ) :
    (∏ p ∈ mirroredRoots s hasZero, (x-p)) =
      (if hasZero then x else 1) * ∏ p ∈ s, (x^2-p^2) := by
  rw [mirroredRoots, prod_union (disjoint_center s hs hasZero),
    prod_union (disjoint_pos_neg s hs), prod_image (fun _ _ _ _ he => neg_injective he),
    ← prod_mul_distrib]
  have he : (∏ p ∈ s, (x-p)*(x-(-p))) = ∏ p ∈ s, (x^2-p^2) :=
    prod_congr rfl fun _ _ => by ring
  rw [he]
  cases hasZero <;> simp [mul_comm]

theorem eval_nodal_mirroredRoots (s : Finset ℝ) (hs : ∀ p ∈ s, 0 < p) (hasZero : Bool) (x : ℝ) :
    (Lagrange.nodal (mirroredRoots s hasZero) id).eval x =
      (if hasZero then x else 1) * (Lagrange.nodal s (fun p => p^2)).eval (x^2) := by
  simpa only [Lagrange.eval_nodal, id_eq] using prod_mirroredRoots_sub s hs hasZero x

private theorem mirroredRoots_image_neg (s : Finset ℝ) (hasZero : Bool) :
    (mirroredRoots s hasZero).image (fun x => -x) = mirroredRoots s hasZero := by
  cases hasZero <;> simp [mirroredRoots, image_union, image_image, union_comm]

private theorem residueWeight_neg_of_parity {s : Finset ℝ}
    (hs : s.image (fun x => -x) = s) (c : ℝ) (Q : ℝ[X])
    (hparity : ∀ x, Q.eval (-x) = (-1:ℝ)^(s.card-1) * Q.eval x)
    {p : ℝ} (hp : p ∈ s) :
    residueWeight s id c Q (-p) = residueWeight s id c Q p := by
  have herase : (s.erase p).image (fun x => -x) = s.erase (-p) := by
    rw [image_erase neg_injective, hs]
  have hweight :
      Lagrange.nodalWeight s id (-p) = (-1:ℝ)^(s.card-1) * Lagrange.nodalWeight s id p := by
    simp only [Lagrange.nodalWeight, id_eq]
    rw [← herase, prod_image (fun _ _ _ _ he => neg_injective he)]
    have hpoint (q : ℝ) : (-p-(-q))⁻¹ = (-1:ℝ)*(p-q)⁻¹ := by
      rw [show -p-(-q) = -(p-q) by ring, inv_neg, neg_one_mul]
    simp_rw [hpoint, prod_mul_distrib, prod_const, card_erase_of_mem hp]
  simp only [residueWeight, id_eq, hparity, hweight]
  have hsign : (-1:ℝ)^(s.card-1) * (-1:ℝ)^(s.card-1) = 1 := by rw [← mul_pow]; simp
  rw [mul_mul_mul_comm, hsign, one_mul]

theorem mirrored_residueWeight_symm (s : Finset ℝ) (hasZero : Bool) (c : ℝ) (Q : ℝ[X])
    (hparity : ∀ x, Q.eval (-x) = (-1:ℝ)^((mirroredRoots s hasZero).card-1) * Q.eval x)
    {p : ℝ} (hp : p ∈ s) :
    residueWeight (mirroredRoots s hasZero) id c Q (-p) =
      residueWeight (mirroredRoots s hasZero) id c Q p :=
  residueWeight_neg_of_parity (mirroredRoots_image_neg s hasZero) c Q hparity
    (mem_union_left _ (mem_union_left _ hp))

end Symmetry

#print axioms eval_nodal_mirroredRoots
#print axioms mirrored_residueWeight_symm


/-- The residue at zero is present exactly when zero is a denominator root. -/
noncomputable def centralResidue (s : Finset ℝ) (hasZero : Bool) (c : ℝ) (Q : ℝ[X]) : ℝ :=
  if hasZero then residueWeight (mirroredRoots s hasZero) id c Q 0 else 0

/-- Pair the two equal residues at each positive and negative pole. -/
theorem eval_div_mirrored_eq_pair_residues (s : Finset ℝ) (hs : ∀ p ∈ s, 0 < p)
    (hasZero : Bool) (c : ℝ) (Q : ℝ[X]) (hdegree : Q.natDegree < (mirroredRoots s hasZero).card)
    (hparity : ∀ z, Q.eval (-z) = (-1 : ℝ)^((mirroredRoots s hasZero).card-1) * Q.eval z)
    {x : ℝ} (hx : ∀ p ∈ mirroredRoots s hasZero, x ≠ p) :
    Q.eval x / (C c * Lagrange.nodal (mirroredRoots s hasZero) id).eval x =
      centralResidue s hasZero c Q / x + ∑ p ∈ s,
        residueWeight (mirroredRoots s hasZero) id c Q p * ((x-p)⁻¹ + (x+p)⁻¹) := by
  let w := residueWeight (mirroredRoots s hasZero) id c Q
  rw [eval_div_nodal_eq_sum_residues _ id c Q Function.injective_id.injOn hdegree hx,
    sum_mirroredRoots _ hs]
  change (if hasZero then w 0 / (x-0) else 0) + ∑ p ∈ s, (w p/(x-p) + w (-p)/(x-(-p))) = _
  have hc : (if hasZero then w 0/(x-0) else 0) = centralResidue s hasZero c Q/x := by
    cases hasZero <;> simp [centralResidue, w]
  rw [hc]
  congr 1
  apply sum_congr rfl
  intro p hp
  rw [show w (-p) = w p from mirrored_residueWeight_symm s hasZero c Q hparity hp]
  simp only [sub_neg_eq_add, div_eq_mul_inv, mul_add]
  rfl

/-- The equality of pole residues preserves the total mass under pairing. -/
theorem sum_mirrored_residueWeight (s : Finset ℝ) (hs : ∀ p ∈ s, 0 < p)
    (hasZero : Bool) (c : ℝ) (Q : ℝ[X]) (hdegree : Q.natDegree < (mirroredRoots s hasZero).card)
    (hparity : ∀ z, Q.eval (-z) = (-1 : ℝ)^((mirroredRoots s hasZero).card-1) * Q.eval z) :
    centralResidue s hasZero c Q + 2 * (∑ p ∈ s, residueWeight (mirroredRoots s hasZero) id c Q p) =
      Q.coeff ((mirroredRoots s hasZero).card-1)/c := by
  rw [← sum_residueWeight _ id c Q Function.injective_id.injOn hdegree,
    sum_mirroredRoots _ hs, centralResidue]
  congr 1
  rw [mul_sum]
  apply sum_congr rfl
  intro p hp
  rw [mirrored_residueWeight_symm s hasZero c Q hparity hp, two_mul]

/-- Cancel the common central factor and compress an even quotient to (x²). -/
theorem eval_div_mirrored_nodals (s t : Finset ℝ)
    (hs : ∀ p ∈ s, 0 < p) (ht : ∀ p ∈ t, 0 < p) (hasZero : Bool) (c e x : ℝ)
    (hx : hasZero = true → x ≠ 0) :
    (C e * Lagrange.nodal (mirroredRoots t hasZero) id).eval x /
      (C c * Lagrange.nodal (mirroredRoots s hasZero) id).eval x =
    (C e * Lagrange.nodal t (fun p => p^2)).eval (x^2) /
      (C c * Lagrange.nodal s (fun p => p^2)).eval (x^2) := by
  simp only [eval_mul, eval_C, eval_nodal_mirroredRoots _ ht, eval_nodal_mirroredRoots _ hs]
  have hnonzero : (if hasZero then x else 1) ≠ 0 := by cases hasZero <;> simp_all
  rw [mul_left_comm e, mul_left_comm c, mul_div_mul_left _ _ hnonzero]

theorem sq_injOn_pos (s : Finset ℝ) (hs : ∀ p ∈ s, 0 < p) :
    Set.InjOn (fun x : ℝ => x^2) (s : Set ℝ) := by
  intro p hp q hq he
  have hp' := hs p hp
  have hq' := hs q hq
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp he).resolve_right (by linarith)

/-- The compressed-square quotient's partial fractions, indexed by original positive poles. -/
theorem eval_div_mirrored_eq_square_residues (s t : Finset ℝ)
    (hs : ∀ p ∈ s, 0 < p) (ht : ∀ p ∈ t, 0 < p) (hasZero : Bool) (c e x : ℝ)
    (hx : hasZero = true → x ≠ 0) (hx' : ∀ p ∈ s, x^2 ≠ p^2)
    (hdegree : (C e * Lagrange.nodal t (fun p => p^2)).natDegree < s.card) :
    (C e * Lagrange.nodal (mirroredRoots t hasZero) id).eval x /
      (C c * Lagrange.nodal (mirroredRoots s hasZero) id).eval x =
    ∑ p ∈ s, residueWeight s (fun p => p^2) c (C e * Lagrange.nodal t (fun p => p^2)) p /
      (x^2-p^2) := by
  rw [eval_div_mirrored_nodals s t hs ht hasZero c e x hx]
  exact eval_div_nodal_eq_sum_residues s _ c _ (sq_injOn_pos s hs) hdegree hx'

#print axioms eval_div_mirrored_eq_pair_residues
#print axioms sum_mirrored_residueWeight
#print axioms eval_div_mirrored_eq_square_residues


/-- Relabel the distinct nodes without changing the nodal polynomial. -/
theorem nodal_image (s : Finset ι) (a : ι → ℝ) (v : ℝ → ℝ)
    (ha : Set.InjOn a (s : Set ι)) :
    Lagrange.nodal (s.image a) v = Lagrange.nodal s (v ∘ a) := by
  simp only [Lagrange.nodal, Function.comp_apply]
  exact prod_image (fun _ hi _ hj he => ha hi hj he)

/-- Relabel the distinct poles without changing any particular residue. -/
theorem residueWeight_image {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℝ) (v : ℝ → ℝ)
    (ha : Set.InjOn a (s : Set ι)) (c : ℝ) (Q : ℝ[X]) {i : ι} (hi : i ∈ s) :
    residueWeight (s.image a) v c Q (a i) = residueWeight s (v ∘ a) c Q i := by
  classical
  have he : (s.image a).erase (a i) = (s.erase i).image a := by
    ext j
    rw [mem_erase, mem_image, mem_image]
    constructor
    · rintro ⟨hne,⟨x,hx,rfl⟩⟩
      exact ⟨x,mem_erase.mpr ⟨fun he => hne (congrArg a he), hx⟩,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨hne,hx⟩ := mem_erase.mp hx
      exact ⟨fun he => hne (ha hx hi he),⟨x,hx,rfl⟩⟩
  simp only [residueWeight, Lagrange.nodalWeight, he]
  rw [prod_image (fun _ hi _ hj he => ha (mem_erase.mp hi).2 (mem_erase.mp hj).2 he)]
  rfl

/-- Apply the increasing-root positivity theorem to an enumeration of the
actual pole sets. The map (v) also permits square compression. -/
theorem residueWeight_pos_of_interlaced_enum {n : ℕ} (a : Fin (n+1) → ℝ) (b : Fin n → ℝ)
    (v : ℝ → ℝ) (ha : Function.Injective a) (hb : Function.Injective b)
    (h : StrictInterlacing (v ∘ a) (v ∘ b)) {c e : ℝ}
    (hc : 0 < c) (he : 0 < e) (i : Fin (n+1)) :
    0 < residueWeight (univ.image a) v c (C e * Lagrange.nodal (univ.image b) v) (a i) := by
  rw [residueWeight_image univ a v ha.injOn c _ (mem_univ _), nodal_image univ b v hb.injOn]
  exact residueWeight_pos h hc he i

/-- Squaring positive poles and interlaced roots keeps the strict order. -/
theorem StrictInterlacing.sq {n : ℕ} {a : Fin (n+1) → ℝ} {b : Fin n → ℝ}
    (h : StrictInterlacing a b) (ha : ∀ i, 0 < a i) :
    StrictInterlacing ((fun x : ℝ => x^2) ∘ a) ((fun x : ℝ => x^2) ∘ b) := by
  constructor
  · intro i j hij
    exact (sq_lt_sq₀ (ha i).le (ha j).le).mpr (h.1 hij)
  · intro i
    have hb := (ha i.castSucc).trans (h.2 i).1
    exact ⟨(sq_lt_sq₀ (ha i.castSucc).le hb.le).mpr (h.2 i).1,
      (sq_lt_sq₀ hb.le (ha i.succ).le).mpr (h.2 i).2⟩

/-- The total mass in the compressed variable is the scaled leading
coefficient ratio of the two nodal polynomials. -/
theorem sum_square_residueWeight (s t : Finset ℝ) (hs : ∀ p ∈ s, 0 < p)
    (hcard : t.card + 1 = s.card) (c e : ℝ) (he : e ≠ 0) :
    (∑ p ∈ s, residueWeight s (fun x => x^2) c (C e * Lagrange.nodal t (fun x => x^2)) p) =
      e/c := by
  have hnd : (C e * Lagrange.nodal t (fun x : ℝ => x^2)).natDegree = t.card := by
    rw [natDegree_C_mul he, Lagrange.natDegree_nodal]
  have hdeg : (C e * Lagrange.nodal t (fun x : ℝ => x^2)).natDegree < s.card := by omega
  rw [sum_residueWeight _ _ _ _ (sq_injOn_pos s hs) hdeg,
    show s.card-1 = (C e * Lagrange.nodal t (fun x : ℝ => x^2)).natDegree by omega]
  change (C e * Lagrange.nodal t (fun x : ℝ => x^2)).leadingCoeff / c = _
  have hmon : (Lagrange.nodal t (fun x : ℝ => x^2)).leadingCoeff = 1 :=
    monic_prod_X_sub_C (fun x : ℝ => x^2) t
  rw [leadingCoeff_mul, leadingCoeff_C, hmon, mul_one]

#print axioms residueWeight_pos_of_interlaced_enum
#print axioms sum_square_residueWeight

private theorem factorial_ratio (m : ℕ) (hm : 3 ≤ m) :
    ((m-1).factorial : ℝ)/(m.factorial : ℝ) = 1/(m:ℝ) ∧
    ((m-2).factorial : ℝ)/(m.factorial : ℝ) = 1/((m:ℝ)*((m:ℝ)-1)) := by
  have h1 : m.factorial = m * (m-1).factorial := by
    simpa only [show m-1+1 = m by omega] using Nat.factorial_succ (m-1)
  have h2 : (m-1).factorial = (m-1) * (m-2).factorial := by
    simpa only [show m-2+1 = m-1 by omega] using Nat.factorial_succ (m-2)
  have h1' : (m.factorial : ℝ) = (m:ℝ) * ((m-1).factorial : ℝ) := by exact_mod_cast h1
  have h2' : ((m-1).factorial : ℝ) = ((m:ℝ)-1) * ((m-2).factorial : ℝ) := by
    rw [h2, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  have hpos (k : ℕ) : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  constructor
  · rw [h1', mul_comm (m:ℝ), div_mul_cancel_left₀ (hpos _).ne', one_div]
  · rw [h1', h2', ← mul_assoc, mul_comm ((m:ℝ)*((m:ℝ)-1)),
      div_mul_cancel_left₀ (hpos _).ne', one_div]

/-- Strict consecutive interlacing gives positive simple-pole residues. Strict
two-step interlacing of the positive roots gives positive residues in the
squared variable. The displayed factorizations fix the exact residue masses. -/
theorem pairedResidues_of_interlaced_factorizations {m n j : ℕ} (hm : 3 ≤ m)
    {P Q R : ℝ[X]} {s t : Finset ℝ} {z : Bool}
    {a : Fin (n+1) → ℝ} {b : Fin n → ℝ} {u : Fin (j+1) → ℝ} {v : Fin j → ℝ}
    (hs : ∀ p ∈ s, 0 < p) (hs1 : ∀ p ∈ s, p < 1)
    (hfull : mirroredRoots s z = univ.image a)
    (hpositive : s = univ.image u) (ht_enum : t = univ.image v)
    (hcon : StrictInterlacing a b) (htwo : StrictInterlacing u v)
    (hP : P = C (m.factorial : ℝ) * Lagrange.nodal (mirroredRoots s z) id)
    (hQ : Q = C ((m-1).factorial : ℝ) * Lagrange.nodal univ b)
    (hR : R = C ((m-2).factorial : ℝ) * Lagrange.nodal (mirroredRoots t z) id)
    (hcard : (mirroredRoots s z).card = m-1)
    (hQpar : ∀ x, Q.eval (-x) = (-1 : ℝ)^(m-2) * Q.eval x) :
    ∃ A : PairedResidues (m:ℝ),
      P = C (m.factorial : ℝ) * Lagrange.nodal (mirroredRoots A.poles A.hasZero) id ∧
      (∀ x, (∀ p ∈ mirroredRoots A.poles A.hasZero, x ≠ p) →
        Q.eval x/P.eval x = A.ratioQ x ∧ R.eval x/P.eval x = A.ratioR x) ∧
      ∀ x, A.sumSquares x = ∑ p ∈ mirroredRoots A.poles A.hasZero, ((x-p)⁻¹)^2 := by
  let c : ℝ := (m.factorial : ℝ)
  let cQ : ℝ := ((m-1).factorial : ℝ)
  let cR : ℝ := ((m-2).factorial : ℝ)
  let q := residueWeight (mirroredRoots s z) id c Q
  let d := residueWeight s (fun p => p^2) c (C cR * Lagrange.nodal t (fun p => p^2))
  have hfact (k : ℕ) : (0:ℝ) < (k.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hc : 0 < c := hfact m
  have hcQ : 0 < cQ := hfact (m-1)
  have hcR : 0 < cR := hfact (m-2)
  obtain ⟨hQmass, hRmass⟩ := factorial_ratio m hm
  have hfullCard : (mirroredRoots s z).card = n+1 := by
    rw [hfull, card_image_of_injective _ hcon.1.injective, card_univ, Fintype.card_fin]
  have hposCard : s.card = j+1 := by
    rw [hpositive, card_image_of_injective _ htwo.1.injective, card_univ, Fintype.card_fin]
  have htCard : t.card = j := by
    rw [ht_enum, card_image_of_injective _ htwo.strictMono_right.injective,
      card_univ, Fintype.card_fin]
  have hQnd : Q.natDegree = n := by
    rw [hQ, natDegree_C_mul hcQ.ne', Lagrange.natDegree_nodal, card_univ, Fintype.card_fin]
  have hQdegree : Q.natDegree < (mirroredRoots s z).card := by omega
  have hQcoeff : Q.coeff ((mirroredRoots s z).card-1) = cQ := by
    rw [show (mirroredRoots s z).card-1 = Q.natDegree by omega]
    change Q.leadingCoeff = cQ
    rw [hQ, leadingCoeff_mul, leadingCoeff_C,
      show (Lagrange.nodal univ b).leadingCoeff = 1 from monic_prod_X_sub_C b univ, mul_one]
  have hQpar' : ∀ x, Q.eval (-x) = (-1 : ℝ)^((mirroredRoots s z).card-1) * Q.eval x := by
    rw [hcard, show m-1-1=m-2 by omega]
    exact hQpar
  have hq : ∀ p ∈ mirroredRoots s z, 0 < q p := by
    intro p hp
    rw [hfull] at hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    have he := residueWeight_pos_of_interlaced_enum a b id hcon.1.injective
      hcon.strictMono_right.injective hcon hc hcQ i
    rw [← hfull, nodal_image univ b id hcon.strictMono_right.injective.injOn] at he
    change 0 < residueWeight (mirroredRoots s z) id c (C ((m-1).factorial : ℝ) *
      Lagrange.nodal univ b) (a i) at he
    rwa [← hQ] at he
  have hu : ∀ i, 0 < u i := fun i => hs _ (hpositive ▸ mem_image_of_mem _ (mem_univ i))
  have ht : ∀ p ∈ t, 0 < p := by
    intro p hp
    rw [ht_enum] at hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact (hu i.castSucc).trans (htwo.2 i).1
  have hd : ∀ p ∈ s, 0 < d p := by
    intro p hp
    rw [hpositive] at hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    have he := residueWeight_pos_of_interlaced_enum u v (fun p => p^2) htwo.1.injective
      htwo.strictMono_right.injective (htwo.sq hu) hc hcR i
    rwa [← hpositive, ← ht_enum] at he
  have hzero (hz : z = true) : (0 : ℝ) ∈ mirroredRoots s z := by simp [mirroredRoots, hz]
  have hcount : 2*(s.card : ℝ)+(if z then 1 else 0) = (m:ℝ)-1 := by
    rw [mirroredRoots_card s hs] at hcard
    have he := congrArg (fun k : ℕ => (k:ℝ)) hcard
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega : 1 ≤ m),
      Nat.cast_one] at he
    cases z <;> simpa using he
  let A : PairedResidues (m:ℝ) :=
    { poles := s
      q := q
      d := d
      qZero := centralResidue s z c Q
      hasZero := z
      pole_pos := hs
      pole_lt_one := hs1
      q_nonneg := fun p hp => (hq p (mem_union_left _ (mem_union_left _ hp))).le
      d_nonneg := fun p hp => (hd p hp).le
      qZero_nonneg := by
        by_cases hz : z = true
        · simpa [centralResidue, q, hz] using (hq 0 (hzero hz)).le
        · simp [centralResidue, hz]
      qZero_of_no_zero := fun hz => by simp [centralResidue, hz]
      q_mass := by
        change centralResidue s z c Q + 2*(∑ p ∈ s, residueWeight (mirroredRoots s z) id c Q p) = _
        rw [sum_mirrored_residueWeight s hs z c Q hQdegree hQpar', hQcoeff]
        exact hQmass
      d_mass := by
        change (∑ p ∈ s, residueWeight s (fun p => p^2) c
          (C cR * Lagrange.nodal t (fun p => p^2)) p) = _
        rw [sum_square_residueWeight s t hs (by omega) c cR hcR.ne']
        exact hRmass
      pole_count := hcount }
  refine ⟨A,hP,?_,?_⟩
  · intro x hx
    have hx0 (hz : z = true) : x ≠ 0 := hx 0 (hzero hz)
    have hsq : ∀ p ∈ s, x^2 ≠ p^2 := by
      intro p hp he
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with he' | he'
      · exact hx p (mem_union_left _ (mem_union_left _ hp)) he'
      · exact hx (-p) (mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hp))) he'
    have hRdegree : (C cR * Lagrange.nodal t (fun p => p^2)).natDegree < s.card := by
      rw [natDegree_C_mul hcR.ne', Lagrange.natDegree_nodal]
      omega
    constructor
    · rw [hP]
      exact eval_div_mirrored_eq_pair_residues s hs z c Q hQdegree hQpar' hx
    · rw [hP,hR]
      exact eval_div_mirrored_eq_square_residues s t hs ht z c cR x hx0 hsq hRdegree
  · intro x
    change A.sumSquares x = ∑ p ∈ mirroredRoots s z, ((x-p)⁻¹)^2
    rw [sum_mirroredRoots s hs z]
    simp [A, PairedResidues.sumSquares, PairedResidues.pairSquares]

#print axioms pairedResidues_of_interlaced_factorizations

end KiwiLean.Wave56_7
