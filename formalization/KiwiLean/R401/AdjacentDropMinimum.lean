module

public import KiwiLean.R401.AdjacentDropCutoff
public import KiwiLean.R401.ColexAlphabet
public import KiwiLean.R401.PencilMacaulayReduction

@[expose] public section

/-!
# R401 §7: the least ordinary prefix and its necessary cost

Choose enough finite letters, use alphabet stability, and work with
the actual lower shadow cardinalities. A full-prefix test proves
existence of the least admissible q. For necessity the last pencil
profile entry supplies one admissible q and bounds each ordinary shadow.
-/

namespace KiwiLean.R401.AdjacentDropMinimum

open ColexShadow Monomial ColexAlphabet ColexCompressionCapacity
open PencilMacaulayReduction
open scoped BigOperators

noncomputable section

/-- Ordinary degree-r shadow of the first q degree-D monomials.
For D positive the chosen alphabet always has room. -/
def ordinaryShadow (D r q : ℕ) : ℕ :=
  (lowerShadowFinset r (initialPrefix q D q)).card

theorem ordinaryShadow_eq_of_fits {v D r q : ℕ} (positiveD : 0 < D)
    (room : q ≤ Fintype.card (Monomial v D)) :
    ordinaryShadow D r q = (lowerShadowFinset r (initialPrefix v D q)).card := by
  rcases le_total q v with small | large
  · exact shadow_card_initialPrefix_stable small
      ((Nat.le_succ q).trans (letters_le_card_monomials q positiveD)) r
  · exact (shadow_card_initialPrefix_stable large room r).symm

theorem ordinaryShadow_monotone {D : ℕ} (positiveD : 0 < D) (r : ℕ) :
    Monotone (ordinaryShadow D r) := by
  intro q Q smaller
  have qRoom : q ≤ Fintype.card (Monomial Q D) :=
    smaller.trans ((Nat.le_succ Q).trans (letters_le_card_monomials Q positiveD))
  rw [ordinaryShadow_eq_of_fits (r := r) positiveD qRoom]
  unfold ordinaryShadow
  apply Finset.card_le_card
  intro w hw
  obtain ⟨u, inPrefix, divides⟩ := (mem_lowerShadowFinset _ _).mp hw
  have inLarge : u ∈ initialPrefix Q D Q :=
    (mem_initialPrefix u).mpr (((mem_initialPrefix u).mp inPrefix).trans_le smaller)
  exact (mem_lowerShadowFinset _ _).mpr ⟨u, inLarge, divides⟩

private theorem shadow_of_full_prefix {v D r : ℕ} (rD : r ≤ D) :
    (lowerShadowFinset r (initialPrefix v D (Fintype.card (Monomial v D)))).card =
      Fintype.card (Monomial v r) := by
  classical
  have full : lowerShadowFinset r (initialPrefix v D (Fintype.card (Monomial v D))) =
      Finset.univ := by
    ext w
    constructor
    · intro _
      exact Finset.mem_univ w
    · intro _
      let u := padLeast rD w
      refine (mem_lowerShadowFinset _ _).mpr
        ⟨u, (mem_initialPrefix u).mpr ((enumeration v D).symm u).isLt, ?_⟩
      simpa only [u, largestFactors_padLeast] using largestFactors_divides rD u
  rw [full, Finset.card_univ]

/-- q is a permissible ordinary prefix for a drop of at least δ. -/
def Admissible (D j δ q : ℕ) : Prop :=
  0 < q ∧ δ + ordinaryShadow D j q ≤ q

/-- A whole degree-D alphabet supplies a strict gap. With δ additional
letters, Pascal supplies at least δ more monomials than in degree j. -/
theorem exists_admissible {D j δ : ℕ} (before : j < D) (δPositive : 0 < δ) :
    ∃ q, Admissible D j δ q := by
  let q := Fintype.card (Monomial δ D)
  have positiveD : 0 < D := (Nat.zero_le j).trans_lt before
  have qPositive : 0 < q :=
    (Nat.zero_lt_succ δ).trans_le (letters_le_card_monomials δ positiveD)
  refine ⟨q, qPositive, ?_⟩
  rw [ordinaryShadow_eq_of_fits (v := δ) positiveD (show q ≤ _ from le_rfl),
    shadow_of_full_prefix before.le]
  change δ + Fintype.card (Monomial δ j) ≤ Fintype.card (Monomial δ D)
  rw [card_monomial, card_monomial, ← Nat.choose_symm_add (a := δ) (b := j),
    ← Nat.choose_symm_add (a := δ) (b := D)]
  have step : δ-1+1 = δ := Nat.sub_add_cancel δPositive
  have lower : δ ≤ (δ+j).choose (δ-1) := by
    have own : δ.choose (δ-1) = δ := by
      simpa only [step] using Nat.choose_succ_self_right (δ-1)
    exact own.ge.trans (Nat.choose_le_choose _ (by omega))
  have pascal : (δ+j+1).choose δ = (δ+j).choose (δ-1) + (δ+j).choose δ := by
    simpa only [step] using Nat.choose_succ_succ' (δ+j) (δ-1)
  calc
    _ ≤ (δ+j+1).choose δ := by rw [pascal]; exact Nat.add_le_add_right lower _
    _ ≤ (δ+D).choose δ := Nat.choose_le_choose _ (by omega)

/-- The actual least ordinary q in §7, with no unproved existence field. -/
def minimumQ {D j δ : ℕ} (before : j < D) (δPositive : 0 < δ) : ℕ := by
  classical
  exact Nat.find (exists_admissible before δPositive)

theorem minimumQ_isLeast {D j δ : ℕ} (before : j < D) (δPositive : 0 < δ) :
    IsLeast {q : ℕ | Admissible D j δ q} (minimumQ before δPositive) := by
  classical
  exact ⟨Nat.find_spec (exists_admissible before δPositive),
    fun _ h => Nat.find_min' (exists_admissible before δPositive) h⟩

/-- The two sums in manuscript (12), expressed with ordinary shadows. -/
def profileCost (D i q : ℕ) : ℕ :=
  (∑ l ∈ Finset.range (D+1), ordinaryShadow D l q) +
    (∑ l ∈ Finset.range (i+1), ordinaryShadow D l q)

theorem profileCost_monotone {D : ℕ} (positiveD : 0 < D) (i : ℕ) :
    Monotone (profileCost D i) := by
  intro q Q smaller
  exact Nat.add_le_add
    (Finset.sum_le_sum (fun l _ => ordinaryShadow_monotone positiveD l smaller))
    (Finset.sum_le_sum (fun l _ => ordinaryShadow_monotone positiveD l smaller))

/-- The terminal pencil rank gives an actually admissible q; every
ordinary degree shadow is bounded by the corresponding certificate rank. -/
theorem admissible_cost_of_certificate {d i n δ : ℕ} (half : 2*(i+1) ≤ d) (δ0 : 0 < δ)
    (C : NumericalCertificate i (i+1) d n δ) :
    ∃ q, Admissible (d-i) (i+1) δ q ∧ profileCost (d-i) i q ≤ n := by
  let D := d-i
  let q := C.x D
  have terminal : d-(i+1)+1 = D := by dsimp [D]; omega
  have gain : δ + C.x (i+1) ≤ q := by
    simpa only [terminal, D, Finset.Icc_self, Finset.sum_singleton, q] using C.gain
  have positive : 0 < q := by omega
  have positiveD : 0 < D := by dsimp [D]; omega
  have room : q ≤ Fintype.card (Monomial q D) :=
    (Nat.le_succ q).trans (letters_le_card_monomials q positiveD)
  let B := initialPrefix q D q
  have Bcard : B.card = C.x D := card_initialPrefix room
  have count (l : ℕ) (lD : l ≤ D) : ordinaryShadow D l q ≤ C.x l :=
    lower_shadow_le_profile B (initialPrefix_lower _ _ _) C.x C.normalized Bcard.le
      C.grows l lD
  have admissible : Admissible D (i+1) δ q := by
    refine ⟨positive, ?_⟩
    exact (Nat.add_le_add_left (count (i+1) (by dsimp [D]; omega)) δ).trans gain
  have iD : i ≤ D := by dsimp [D]; omega
  have sums :
      profileCost D i q ≤
        (∑ l ∈ Finset.range (D+1), C.x l) + (∑ l ∈ Finset.range (i+1), C.x l) :=
    Nat.add_le_add
      (Finset.sum_le_sum (fun l hl => count l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))))
      (Finset.sum_le_sum (fun l hl => count l
        ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)).trans iD)))
  refine ⟨q, admissible, sums.trans ?_⟩
  simpa only [← Nat.range_succ_eq_Icc_zero, D] using C.cost

theorem minimum_cost_le_of_certificate {d i n δ : ℕ} (half : 2*(i+1) ≤ d)
    (δ0 : 0 < δ) (C : NumericalCertificate i (i+1) d n δ) :
    profileCost (d-i) i (minimumQ (by omega : i+1 < d-i) δ0) ≤ n := by
  obtain ⟨q, admissible, cost⟩ := admissible_cost_of_certificate half δ0 C
  have least := (minimumQ_isLeast (by omega : i+1 < d-i) δ0).2 admissible
  exact (profileCost_monotone (by omega : 0 < d-i) i least).trans cost

end

end KiwiLean.R401.AdjacentDropMinimum
