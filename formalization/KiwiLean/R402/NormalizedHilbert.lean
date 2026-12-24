import KiwiLean.ThirdParty.AnthropicMacaulay.Growth
import KiwiLean.R401.MacaulayTransport
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.NatCard

/-!
# Uniform deletion and normalized Hilbert growth

A degree-(r+1) standard monomial contributes r+1 letter occurrences.
Deleting one occurrence of variable i recovers a degree-r standard
monomial with weight m_i+1. Thus the total weight from the upper degree
is at most (r+n+1) times the lower count for n+1 variables.

Only the separately checked leading-monomial count is reused from
the R401 supplier; this does not apply or reprove its Macaulay theorem.
-/

namespace KiwiLean.R402.NormalizedHilbert

open scoped BigOperators
open Module
open KiwiLean.R401.InverseSystemQuotient
open KiwiLean.ThirdParty.AnthropicMacaulay.MacaulayRed

noncomputable section

variable (n : ℕ) (K : Type*) [Field K]

/-- Standard monomials: the complement of the actual leading
monomials of the corresponding homogeneous ideal piece. -/
def standards (J : Ideal (MvPolynomial (Fin (n+1)) K)) (r : ℕ) :
    Finset (Fin (n+1) →₀ ℕ) :=
  Mon n r \ LM n K J r

theorem standards_card (J : Ideal (MvPolynomial (Fin (n+1)) K)) (r : ℕ) :
    (standards n K J r).card = finrank K (quotientPiece J r) := by
  unfold standards
  rw [Finset.card_sdiff_of_subset (LM_subset n K J r)]
  have h := finrank_piece_add n K J r
  change finrank K (quotientPiece J r) + (LM n K J r).card = (Mon n r).card at h
  omega

/-- Stars and bars gives the ambient homogeneous dimension. -/
theorem monomial_card (r : ℕ) : (Mon n r).card = (r+n).choose n := by
  let toCount : ↥(Mon n r) ≃ {f : Fin (n+1) →₀ ℕ // f.sum (fun _ ↦ id) = r} :=
    { toFun := fun f => ⟨f.val,(mem_Mon n r f.val).mp f.property⟩
      invFun := fun f => ⟨f.val,(mem_Mon n r f.val).mpr f.property⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl }
  calc
    (Mon n r).card = Nat.card ↥(Mon n r) := by rw [Nat.card_eq_fintype_card,Fintype.card_coe]
    _ = Nat.card (Sym (Fin (n+1)) r) := Nat.card_congr
      (toCount.trans (Sym.equivNatSum (Fin (n+1)) r).symm)
    _ = (r+n).choose r := by
      rw [Sym.natCard_sym_eq_choose,Nat.card_fin,
        show n + 1 + r - 1 = r+n by omega]
    _ = (r+n).choose n := Nat.choose_symm_add

theorem homogeneous_finrank (r : ℕ) :
    finrank K (MvPolynomial.homogeneousSubmodule (Fin (n+1)) K r) = (r+n).choose n := by
  rw [finrank_homogeneousSubmodule n K r,monomial_card n r]

variable {n K}

private theorem delete_add {m : Fin (n+1) →₀ ℕ} {i : Fin (n+1)} (positive : 0 < m i) :
    m - Finsupp.single i 1 + Finsupp.single i 1 = m :=
  tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr positive.ne'))

private theorem delete_standard (J : Ideal (MvPolynomial (Fin (n+1)) K)) {r : ℕ}
    {m : Fin (n+1) →₀ ℕ} {i : Fin (n+1)}
    (upper : m ∈ standards n K J (r+1)) (positive : 0 < m i) :
    m-Finsupp.single i 1 ∈ standards n K J r := by
  have upper' := Finset.mem_sdiff.mp upper
  have degreeUpper := (mem_Mon n (r+1) m).mp upper'.1
  have degreeLower := congrArg (fun f : Fin (n+1) →₀ ℕ => f.degree) (delete_add positive)
  rw [map_add,Finsupp.degree_single,degreeUpper] at degreeLower
  refine Finset.mem_sdiff.mpr ⟨(mem_Mon n r _).mpr (by omega),?_⟩
  intro bad
  have badUpper := add_single_mem_LM n K J r bad i
  exact upper'.2 (delete_add positive ▸ badUpper)

/-- For a fixed variable, each surviving deletion has exactly the
lower monomial's multiplicity plus one as its weight. -/
private theorem weighted_one_variable (J : Ideal (MvPolynomial (Fin (n+1)) K))
    (r : ℕ) (i : Fin (n+1)) :
    (∑ m ∈ standards n K J (r+1), m i) ≤ ∑ m ∈ standards n K J r, (m i+1) := by
  classical
  have filterEq : (∑ m ∈ (standards n K J (r+1)).filter (fun m => 0 < m i), m i) =
      ∑ m ∈ standards n K J (r+1), m i :=
    Finset.sum_filter_of_ne (fun _ _ nonzero => Nat.pos_of_ne_zero nonzero)
  rw [← filterEq]
  apply Finset.sum_le_sum_of_injOn (fun m => m - Finsupp.single i 1)
  · intro a ha b hb eq
    have aPos := (Finset.mem_filter.mp ha).2
    have bPos := (Finset.mem_filter.mp hb).2
    calc
      a = a - Finsupp.single i 1 + Finsupp.single i 1 := (delete_add aPos).symm
      _ = b - Finsupp.single i 1 + Finsupp.single i 1 :=
        congrArg (fun x => x + Finsupp.single i 1) eq
      _ = b := delete_add bPos
  · intro a ha
    obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp ha
    exact delete_standard J (Finset.mem_filter.mp hm).1 (Finset.mem_filter.mp hm).2
  · intro m hm
    have eq := congrArg (fun a : Fin (n+1) →₀ ℕ => a i) (delete_add (Finset.mem_filter.mp hm).2)
    simp only [Finsupp.add_apply,Finsupp.single_eq_same] at eq
    exact eq.ge
  · intro m _ _
    exact Nat.zero_le (m i+1)

/-- The weighted double count on the actual quotient Hilbert entries. -/
theorem weighted_adjacent_hilbert (J : Ideal (MvPolynomial (Fin (n+1)) K)) (r : ℕ) :
    (r+1) * finrank K (quotientPiece J (r+1)) ≤ (r+n+1) * finrank K (quotientPiece J r) := by
  rw [← standards_card n K J (r+1),← standards_card n K J r]
  have deg {j : ℕ} {m : Fin (n+1) →₀ ℕ} (hm : m ∈ standards n K J j) : m.degree = j :=
    (mem_Mon n j m).mp (Finset.mem_sdiff.mp hm).1
  calc
    (r+1)*(standards n K J (r+1)).card = ∑ m ∈ standards n K J (r+1), (r+1) := by
      simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,mul_comm]
    _ = ∑ m ∈ standards n K J (r+1), ∑ i : Fin (n+1), m i := by
      apply Finset.sum_congr rfl
      intro m hm
      rw [← Finsupp.degree_eq_sum,deg hm]
    _ = ∑ i : Fin (n+1), ∑ m ∈ standards n K J (r+1), m i := Finset.sum_comm
    _ ≤ ∑ i : Fin (n+1), ∑ m ∈ standards n K J r, (m i+1) :=
      Finset.sum_le_sum (fun i _ => weighted_one_variable J r i)
    _ = ∑ m ∈ standards n K J r, ∑ i : Fin (n+1), (m i+1) := Finset.sum_comm
    _ = ∑ m ∈ standards n K J r, (r+n+1) := by
      apply Finset.sum_congr rfl
      intro m hm
      rw [Finset.sum_add_distrib,← Finsupp.degree_eq_sum,deg hm]
      simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,Nat.cast_id,mul_one]
      omega
    _ = (r+n+1)*(standards n K J r).card := by
      simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,mul_comm]

/-- The exact dimension ratio, stated without division. -/
theorem normalized_adjacent_cross (J : Ideal (MvPolynomial (Fin (n+1)) K)) (r : ℕ) :
    finrank K (quotientPiece J (r+1)) * (r+n).choose n ≤
      finrank K (quotientPiece J r) * (r+1+n).choose n := by
  have countEq : (r+n+1) * (r+n).choose n = (r+1) * (r+1+n).choose n := by
    have h := Nat.choose_mul_succ_eq (r+n) n
    rw [show r+n+1-n=r+1 by omega] at h
    calc
      (r+n+1) * (r+n).choose n = (r+n).choose n * (r+n+1) := Nat.mul_comm _ _
      _ = (r+n+1).choose n * (r+1) := h
      _ = (r+1) * (r+1+n).choose n := by rw [Nat.mul_comm,show r+n+1=r+1+n by omega]
  have weighted := Nat.mul_le_mul_right ((r+n).choose n) (weighted_adjacent_hilbert J r)
  have cross : (r+1)*(finrank K (quotientPiece J (r+1))*(r+n).choose n) ≤
      (r+1)*(finrank K (quotientPiece J r)*(r+1+n).choose n) := by
    calc
      (r+1)*(finrank K (quotientPiece J (r+1))*(r+n).choose n) ≤
        (r+n+1)*finrank K (quotientPiece J r)*(r+n).choose n := by
          simpa only [Nat.mul_assoc] using weighted
      _ = finrank K (quotientPiece J r)*((r+n+1)*(r+n).choose n) := by ac_rfl
      _ = (r+1)*(finrank K (quotientPiece J r)*(r+1+n).choose n) := by rw [countEq]; ac_rfl
  exact Nat.le_of_mul_le_mul_left cross (by omega)

/-- The normalized Hilbert function is nonincreasing, all degrees. -/
theorem normalized_hilbert_antitone (J : Ideal (MvPolynomial (Fin (n+1)) K)) :
    Antitone (fun r : ℕ => (finrank K (quotientPiece J r) : ℚ) / ((r+n).choose n : ℚ)) := by
  apply antitone_nat_of_succ_le
  intro r
  have pos (t : ℕ) : 0 < ((t+n).choose n : ℚ) := by exact_mod_cast (Nat.choose_pos (by omega : n≤t+n))
  apply (div_le_div_iff₀ (pos (r+1)) (pos r)).mpr
  exact_mod_cast normalized_adjacent_cross J r

theorem normalized_hilbert_cross (J : Ideal (MvPolynomial (Fin (n+1)) K))
    {s k : ℕ} (order : s≤k) :
    finrank K (quotientPiece J k)*(s+n).choose n ≤ finrank K (quotientPiece J s)*(k+n).choose n := by
  have pos (t : ℕ) : 0 < ((t+n).choose n : ℚ) := by exact_mod_cast (Nat.choose_pos (by omega : n≤t+n))
  have h := (div_le_div_iff₀ (pos k) (pos s)).mp (normalized_hilbert_antitone J order)
  exact_mod_cast h

end

end KiwiLean.R402.NormalizedHilbert
