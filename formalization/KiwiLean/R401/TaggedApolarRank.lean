module

public import KiwiLean.R401.ColexRealizationShadow
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

/-!
# R401 §5: the two tagged apolar blocks

An old degree-r operator can act on a tag provided its exponents are
dominated by that tag's old term. A successful tagged output determines
the input operator uniquely, since the input plus the output is exactly
the exponent vector of that tag's old term. Thus the living columns
have private pivot coordinates, even though several terms can share
the same old divisor.
-/

namespace KiwiLean.R401.TaggedApolarRank

open scoped BigOperators
open Module ColexRealizationShadow

noncomputable section

variable {K σ τ : Type*} [Field K] [Fintype σ]

/-- An ordinary degree-r exponent dividing some tagged old term. -/
abbrev TaggedDivisor (terms : τ → σ → ℕ) (r : ℕ) :=
  {a : Exponent σ r // ∃ z, ∀ x, a.val x ≤ terms z x}

instance (terms : τ → σ → ℕ) (r : ℕ) : Fintype (TaggedDivisor terms r) :=
  Fintype.ofFinite _

/-- The old-to-tagged contraction matrix. Its entry pairs an old
input a with the output monomial (z,b) via a+b=terms(z). -/
def cross (terms : τ → σ → ℕ) (coeff : τ → K) (r s : ℕ) :
    Matrix (τ × Exponent σ s) (Exponent σ r) K := by
  classical
  exact fun b a => if (fun x => a.val x+b.2.val x) = terms b.1 then coeff b.1 else 0

theorem cross_apply (terms : τ → σ → ℕ) (coeff : τ → K) {r s : ℕ}
    (b : τ × Exponent σ s) (a : Exponent σ r) :
    cross terms coeff r s b a = (if (fun x => a.val x+b.2.val x) = terms b.1 then coeff b.1 else 0) := by
  classical
  rfl

theorem sum_pointwise_sub {a b : σ → ℕ} (lower : ∀ x, a x ≤ b x) :
    (∑ x, (b x - a x)) = (∑ x, b x)-(∑ x, a x) := by
  have sumEq : (∑ x, (b x - a x)) + (∑ x, a x) = ∑ x, b x := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    exact Nat.sub_add_cancel (lower x)
  omega

/-- Columns with one private nonzero row each are independent over the field. -/
theorem linearIndependent_of_private_coordinate {ι ρ : Type*} (columns : ι → ρ → K)
    (pivot : ι → ρ) (diag : ∀ a, columns a (pivot a) ≠ 0)
    (off : ∀ a b, b ≠ a → columns b (pivot a) = 0) :
    LinearIndependent K columns := by
  classical
  rw [linearIndependent_iff']
  intro T g dependent a ha
  have atPivot := congrFun dependent (pivot a)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at atPivot
  rw [Finset.sum_eq_single a] at atPivot
  · exact (mul_eq_zero.mp atPivot).resolve_right (diag a)
  · intro b _ hba
    rw [off a b hba, mul_zero]
  · exact fun missing => (missing ha).elim

theorem cross_col_zero_when_not_divisor (terms : τ → σ → ℕ) (coeff : τ → K)
    {r s : ℕ} (a : Exponent σ r) (dead : ¬∃ z, ∀ x, a.val x ≤ terms z x) :
    (cross terms coeff r s).col a = 0 := by
  funext b
  rw [Matrix.col_apply, cross_apply, Pi.zero_apply, ite_eq_right]
  intro equal
  apply dead
  refine ⟨b.1,fun x => ?_⟩
  have hx := congrFun equal x
  omega

/-- The rank is exactly the number of distinct divisors, not the number
of terms or the number of successful (input, tag) pairs. -/
theorem cross_rank [Fintype τ] (terms : τ → σ → ℕ) (coeff : τ → K)
    (nonzero : ∀ z, coeff z ≠ 0) (r s : ℕ) (degree : ∀ z, (∑ x, terms z x) = r+s) :
    (cross terms coeff r s).rank = Fintype.card (TaggedDivisor terms r) := by
  classical
  let M := cross terms coeff r s
  let cols (a : TaggedDivisor terms r) := M.col a.val
  let pick (a : TaggedDivisor terms r) := Classical.choose a.property
  have bound (a : TaggedDivisor terms r) (x : σ) : a.val.val x ≤ terms (pick a) x :=
    Classical.choose_spec a.property x
  let pivot (a : TaggedDivisor terms r) : τ × Exponent σ s :=
    ⟨pick a,⟨fun x => terms (pick a) x-a.val.val x, by
      rw [sum_pointwise_sub (bound a), degree, a.val.property]
      omega⟩⟩
  have agrees (a : TaggedDivisor terms r) :
      (fun x => a.val.val x+(pivot a).2.val x) = terms (pivot a).1 := by
    funext x
    change a.val.val x + (terms (pick a) x-a.val.val x) = terms (pick a) x
    have hx := bound a x
    omega
  have atPivot (a : TaggedDivisor terms r) : cols a (pivot a) ≠ 0 := by
    change cross terms coeff r s (pivot a) a.val ≠ _
    rw [cross_apply, ite_eq_left (agrees a)]
    exact nonzero _
  have off (a b : TaggedDivisor terms r) (ne : b ≠ a) : cols b (pivot a) = 0 := by
    change cross terms coeff r s (pivot a) b.val = _
    rw [cross_apply, ite_eq_right]
    intro matchAt
    apply ne
    apply Subtype.ext
    apply Subtype.ext
    funext x
    have left := congrFun matchAt x
    have right := congrFun (agrees a) x
    omega
  have indep := linearIndependent_of_private_coordinate cols pivot atPivot off
  have spans : Submodule.span K (Set.range M.col) = Submodule.span K (Set.range cols) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨a,rfl⟩
      by_cases live : ∃ z, ∀ x, a.val x ≤ terms z x
      · exact Submodule.subset_span ⟨⟨a,live⟩,rfl⟩
      · rw [cross_col_zero_when_not_divisor terms coeff a live]
        exact Submodule.zero_mem _
    · apply Submodule.span_le.mpr
      rintro _ ⟨a,rfl⟩
      exact Submodule.subset_span ⟨a.val,rfl⟩
  change M.rank = _
  rw [Matrix.rank_eq_finrank_span_cols, spans, finrank_span_eq_card indep]


/-- Reordering row blocks makes the two cross terms and pure-power term
block diagonal. The dimension of a product of images adds. -/
theorem rank_fromBlocks_diagonal {l m n o : Type*}
    [Fintype l] [Fintype m] [Fintype n] [Fintype o] (A : Matrix n l K) (B : Matrix o m K) :
    (Matrix.fromBlocks A 0 0 B).rank = A.rank+B.rank := by
  let D := Matrix.fromBlocks A 0 0 B
  let e := LinearEquiv.sumPiEquivProdPi K n o (fun _ => K)
  have splitMul (x : l ⊕ m → K) :
      e (D.mulVecLin x) = (A.mulVecLin (x ∘ Sum.inl), B.mulVecLin (x ∘ Sum.inr)) := by
    rw [Matrix.mulVecLin_apply, show D=Matrix.fromBlocks A 0 0 B from rfl,
      Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, Matrix.zero_mulVec, add_zero, zero_add]
    rfl
  have mapEq : (D.mulVecLin.range).map e.toLinearMap = A.mulVecLin.range.prod B.mulVecLin.range := by
    ext y
    constructor
    · rintro ⟨_,⟨x,rfl⟩,rfl⟩
      change e (D.mulVecLin x) ∈ A.mulVecLin.range.prod B.mulVecLin.range
      rw [splitMul]
      exact ⟨⟨_,rfl⟩,⟨_,rfl⟩⟩
    · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
      refine ⟨D.mulVecLin (Sum.elim a b),⟨_,rfl⟩,?_⟩
      change e (D.mulVecLin (Sum.elim a b)) = y
      rw [splitMul]
      exact Prod.ext ha hb
  calc
    D.rank = finrank K D.mulVecLin.range := rfl
    _ = finrank K (D.mulVecLin.range.map e.toLinearMap) := (e.finrank_map_eq _).symm
    _ = finrank K (A.mulVecLin.range.prod B.mulVecLin.range) := by rw [mapEq]
    _ = A.rank+B.rank := by
      rw [(Submodule.prodEquiv A.mulVecLin.range B.mulVecLin.range).finrank_eq, Module.finrank_prod]
      rfl

section Reduced

variable {ω : Type*}

/-- The reduced middle-degree matrix, with its active row and column
types. The first cross block raises the number of tag variables by
one; the transposed cross block has one tag in the input; the last
block pairs the pure powers. -/
def reducedPairing (terms : τ → σ → ℕ) (coeff : τ → K) (pureCoeff : ω → K) (r s : ℕ) :
    Matrix ((τ × Exponent σ (s-1)) ⊕ (Exponent σ s ⊕ ω))
      (Exponent σ r ⊕ ((τ × Exponent σ (r-1)) ⊕ ω)) K := by
  classical
  exact Matrix.fromBlocks (cross terms coeff r (s-1)) 0 0
    (Matrix.fromBlocks (cross terms coeff s (r-1)).transpose 0 0 (Matrix.diagonal pureCoeff))

theorem reducedPairing_rank [Fintype τ] [Fintype ω] (terms : τ → σ → ℕ)
    (coeff : τ → K) (pureCoeff : ω → K) (coeffNonzero : ∀ z, coeff z ≠ 0)
    (pureNonzero : ∀ p, pureCoeff p ≠ 0) {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    (degree : ∀ z, (∑ x, terms z x) = r+s-1) :
    (reducedPairing terms coeff pureCoeff r s).rank =
      Fintype.card (TaggedDivisor terms r)+Fintype.card (TaggedDivisor terms s)+Fintype.card ω := by
  classical
  have hR (z) : (∑ x, terms z x) = r+(s-1) := by have := degree z; omega
  have hS (z) : (∑ x, terms z x) = s+(r-1) := by have := degree z; omega
  rw [reducedPairing, rank_fromBlocks_diagonal, rank_fromBlocks_diagonal,
    Matrix.rank_transpose, cross_rank terms coeff coeffNonzero r (s-1) hR,
    cross_rank terms coeff coeffNonzero s (r-1) hS, Matrix.rank_diagonal]
  have hCard : Fintype.card {i // pureCoeff i ≠ 0} = Fintype.card ω :=
    Fintype.card_congr ⟨Subtype.val, fun i => ⟨i,pureNonzero i⟩, fun _ => rfl, fun _ => rfl⟩
  rw [hCard, add_assoc]

end Reduced

section Prefix

open ColexShadow Monomial

variable {v D r : ℕ}

/-- Old exponents in y^e T, for one ordinary tag per prefix member. -/
def paddedTerms (A : Finset (Monomial v D)) (extra : ℕ) : A → Fin (v+1) → ℕ :=
  fun z => (padLeast (Nat.le_add_right D extra) z.val).exponent

theorem taggedDivisor_padded_card (rD : r ≤ D) (A : Finset (Monomial v D))
    (lower : IsLowerSet (A : Set (Monomial v D))) (extra : ℕ) :
    Fintype.card (TaggedDivisor (paddedTerms A extra) r) = (lowerShadowFinset r A).card := by
  let e := exponentEquiv v r
  have predicate (p : Monomial v r) :
      p ∈ lowerShadowFinset r A ↔ ∃ z : A, ∀ x, (e p).val x ≤ paddedTerms A extra z x := by
    rw [mem_lowerShadowFinset, ← shadow_map_padLeast rD (Nat.le_add_right D extra) lower]
    constructor
    · rintro ⟨w,⟨a,ha,rfl⟩,pb⟩
      exact ⟨⟨a,ha⟩,factorDivides_iff_exponent_le.mp pb⟩
    · rintro ⟨⟨a,ha⟩,pa⟩
      exact ⟨padLeast (Nat.le_add_right D extra) a,⟨a,ha,rfl⟩,
        factorDivides_iff_exponent_le.mpr pa⟩
  let iso : (lowerShadowFinset r A : Type) ≃ TaggedDivisor (paddedTerms A extra) r :=
    { toFun := fun p => ⟨e p.val, (predicate p.val).mp p.property⟩
      invFun := fun q => ⟨e.symm q.val,(predicate (e.symm q.val)).mpr (by
        rw [e.apply_symm_apply]; exact q.property)⟩
      left_inv := fun p => Subtype.ext (e.symm_apply_apply p.val)
      right_inv := fun q => Subtype.ext (e.apply_symm_apply q.val) }
  rw [← Fintype.card_coe]
  exact (Fintype.card_congr iso).symm

/-- The exact middle-degree rank expression for (11)'s reduced matrix:
two true colex-shadow cardinalities, plus one per fresh pure power. -/
theorem colexPrefix_reducedPairing_rank {ω : Type*} [Fintype ω]
    (v d i M r : ℕ) (hi : 0 < i) (ir : i ≤ r) (middle : r ≤ d-i)
    (tagCoeff : initialPrefix v (d-i) M → K) (pureCoeff : ω → K)
    (tagNonzero : ∀ z, tagCoeff z ≠ 0) (pureNonzero : ∀ w, pureCoeff w ≠ 0) :
    (reducedPairing (paddedTerms (initialPrefix v (d-i) M) (i-1)) tagCoeff pureCoeff r (d-r)).rank =
      (lowerShadowFinset r (initialPrefix v (d-i) M)).card +
      (lowerShadowFinset (d-r) (initialPrefix v (d-i) M)).card + Fintype.card ω := by
  have degree (z : initialPrefix v (d-i) M) :
      (∑ x, paddedTerms (initialPrefix v (d-i) M) (i-1) z x) = r+(d-r)-1 := by
    change (∑ x, (padLeast (Nat.le_add_right (d-i) (i-1)) z.val).exponent x) = _
    rw [sum_exponent]
    omega
  rw [reducedPairing_rank _ _ _ tagNonzero pureNonzero (by omega) (by omega) degree,
    taggedDivisor_padded_card middle _ (initialPrefix_lower _ _ _) _,
    taggedDivisor_padded_card (by omega : d-r≤d-i) _ (initialPrefix_lower _ _ _) _]

end Prefix

end

end KiwiLean.R401.TaggedApolarRank
