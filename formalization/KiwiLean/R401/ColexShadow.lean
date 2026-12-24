module

public import Mathlib.Data.Fintype.Sort
public import Mathlib.Data.List.NodupEquivFin
public import Mathlib.Data.List.Sort
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Order.PiLex
public import Mathlib.Tactic

@[expose] public section

/-!
# R401: the colex shadow of an initial segment

A monomial is represented by its factors in decreasing variable order,
allowing repeats. The lexicographic order on those factors is the
colex order on their exponent vectors. Variable zero is the filler y.
-/

namespace KiwiLean.R401

namespace ColexShadow

/-- Degree k monomials in y and v additional variables, recorded in decreasing
factor order. Lex order on the tuples compares their largest differing factors. -/
abbrev Monomial (v k : ℕ) :=
  { w : Lex (Fin k → Fin (v + 1)) // Antitone (ofLex w) }

noncomputable section

noncomputable instance (v k : ℕ) : Fintype (Monomial v k) := Fintype.ofFinite _

namespace Monomial

variable {v k r D : ℕ}

def factor (w : Monomial v k) (i : Fin k) : Fin (v + 1) := ofLex w.1 i

theorem factor_antitone (w : Monomial v k) : Antitone w.factor := w.property

@[ext] theorem ext {a b : Monomial v k} (h : ∀ i, a.factor i = b.factor i) : a = b :=
  Subtype.ext (funext h)

theorem lt_iff_first_difference {a b : Monomial v k} :
    a < b ↔ ∃ i : Fin k, (∀ j, j < i → a.factor j = b.factor j) ∧ a.factor i < b.factor i :=
  Iff.rfl

theorem le_of_factorwise {a b : Monomial v k} (h : ∀ i, a.factor i ≤ b.factor i) : a ≤ b := by
  by_contra hn
  obtain ⟨i, _, hi⟩ := lt_iff_first_difference.mp (lt_of_not_ge hn)
  exact (not_lt_of_ge (h i)) hi

/-- Keep the r largest factors. -/
def largestFactors (h : r ≤ D) (w : Monomial v D) : Monomial v r :=
  ⟨toLex (fun i => w.factor (Fin.castLE h i)), fun _ _ hij => w.factor_antitone hij⟩

@[simp] theorem factor_largestFactors (h : r ≤ D) (w : Monomial v D) (i : Fin r) :
    (largestFactors h w).factor i = w.factor (Fin.castLE h i) := rfl

theorem largestFactors_mono (h : r ≤ D) : Monotone (@largestFactors v r D h) := by
  intro a b hab
  rcases lt_or_eq_of_le hab with hlt | rfl
  · obtain ⟨i, hearly, hdiff⟩ := lt_iff_first_difference.mp hlt
    by_cases hi : i.val < r
    · apply le_of_lt
      refine lt_iff_first_difference.mpr ⟨⟨i.val, hi⟩, ?_, ?_⟩
      · intro j hj
        exact hearly (Fin.castLE h j) hj
      · exact hdiff
    · apply le_of_eq
      apply Monomial.ext
      intro j
      exact hearly (Fin.castLE h j) (by change j.val < i.val; omega)
  · rfl

theorem lt_of_largestFactors_lt (h : r ≤ D) {a b : Monomial v D}
    (hab : largestFactors h a < largestFactors h b) : a < b :=
  lt_of_not_ge fun hba => (not_lt_of_ge (largestFactors_mono h hba)) hab

/-- Append a constant factor c to reach degree D. The hypothesis says that
c does not exceed any factor already present. -/
def pad (_h : r ≤ D) (w : Monomial v r) (c : Fin (v + 1))
    (small : ∀ i, c ≤ w.factor i) : Monomial v D :=
  ⟨toLex (fun i => if hi : i.val < r then w.factor ⟨i.val, hi⟩ else c), by
    intro i j hij
    change (if hj : j.val < r then w.factor ⟨j.val, hj⟩ else c) ≤
      (if hi : i.val < r then w.factor ⟨i.val, hi⟩ else c)
    by_cases hj : j.val < r
    · have hi : i.val < r := lt_of_le_of_lt hij hj
      rw [dite_eq_left hj, dite_eq_left hi]
      exact w.factor_antitone hij
    · rw [dite_eq_right hj]
      split_ifs with hi
      · exact small _
      · rfl⟩

theorem factor_pad_below (h : r ≤ D) (w : Monomial v r) (c : Fin (v + 1))
    (small : ∀ i, c ≤ w.factor i) (i : Fin D) (hi : i.val < r) :
    (pad h w c small).factor i = w.factor ⟨i.val, hi⟩ := by
  change (if hi' : i.val < r then w.factor ⟨i.val, hi'⟩ else c) = _
  rw [dite_eq_left hi]

theorem factor_pad_above (h : r ≤ D) (w : Monomial v r) (c : Fin (v + 1))
    (small : ∀ i, c ≤ w.factor i) (i : Fin D) (hi : r ≤ i.val) :
    (pad h w c small).factor i = c := by
  change (if hi' : i.val < r then w.factor ⟨i.val, hi'⟩ else c) = _
  rw [dite_eq_right (not_lt_of_ge hi)]

@[simp] theorem largestFactors_pad (h : r ≤ D) (w : Monomial v r) (c : Fin (v + 1))
    (small : ∀ i, c ≤ w.factor i) : largestFactors h (pad h w c small) = w := by
  apply Monomial.ext
  intro i
  exact factor_pad_below h w c small (Fin.castLE h i) i.isLt

/-- Supply the missing degree with the least variable y. -/
def padLeast (h : r ≤ D) (w : Monomial v r) : Monomial v D :=
  pad h w 0 (fun _ => Fin.zero_le _)

@[simp] theorem largestFactors_padLeast (h : r ≤ D) (w : Monomial v r) :
    largestFactors h (padLeast h w) = w :=
  largestFactors_pad h w _ _

/-- Comparison with the smallest extension is determined by the retained factors. -/
theorem padLeast_le_iff (h : r ≤ D) {a : Monomial v r} {w : Monomial v D} :
    padLeast h a ≤ w ↔ a ≤ largestFactors h w := by
  constructor
  · intro hle
    simpa using largestFactors_mono h hle
  · intro hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact le_of_lt (lt_of_largestFactors_lt h (by simpa using hlt))
    · apply le_of_factorwise
      intro i
      by_cases hi : i.val < r
      · rw [padLeast, factor_pad_below h a _ _ i hi, heq, factor_largestFactors]
        rfl
      · rw [padLeast, factor_pad_above h a _ _ i (Nat.le_of_not_gt hi)]
        exact Fin.zero_le _

theorem padLeast_mono (h : r ≤ D) : Monotone (@padLeast v r D h) := by
  intro a b hab
  exact (padLeast_le_iff h).mpr (by simpa using hab)

private theorem index_le_of_strictMono {n m : ℕ} {e : Fin n → Fin m} (he : StrictMono e) (i : Fin n) :
    i.val ≤ (e i).val := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    induction i using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have h : e i.castSucc < e i.succ := he Fin.castSucc_lt_succ
      exact (Nat.succ_le_succ ih).trans (Nat.succ_le_of_lt h)

/-- Multiset divisibility in the decreasing-factor presentation: the
divisor's factors occur as an ordered subtuple. -/
def FactorDivides (p : Monomial v r) (w : Monomial v D) : Prop :=
  ∃ e : Fin r → Fin D, StrictMono e ∧ ∀ i, p.factor i = w.factor (e i)

theorem largestFactors_divides (h : r ≤ D) (w : Monomial v D) : FactorDivides (largestFactors h w) w :=
  ⟨Fin.castLE h, fun _ _ hij => hij, fun _ => rfl⟩

/-- The largest possible degree-r divisor is obtained by deleting the
smallest D-r factors. -/
theorem le_largestFactors_of_factorDivides (h : r ≤ D) {p : Monomial v r} {w : Monomial v D}
    (hpw : FactorDivides p w) : p ≤ largestFactors h w := by
  obtain ⟨e, he, same⟩ := hpw
  apply le_of_factorwise
  intro i
  rw [same, factor_largestFactors]
  exact w.factor_antitone (index_le_of_strictMono he i)

/-- The exponent of a variable is the number of its occurrences in the
decreasing factor tuple. -/
def exponent (w : Monomial v k) (letter : Fin (v + 1)) : ℕ :=
  (Finset.univ.filter fun i => w.factor i = letter).card

private theorem colex_exponents_of_lt {a b : Monomial v k} (hab : a < b) :
    toColex a.exponent < toColex b.exponent := by
  obtain ⟨i, earlier, smaller⟩ := lt_iff_first_difference.mp hab
  let c := b.factor i
  have tailA {j : Fin k} (hj : i ≤ j) : a.factor j < c :=
    (a.factor_antitone hj).trans_lt smaller
  have tailB {j : Fin k} (hj : i ≤ j) : b.factor j ≤ c := b.factor_antitone hj
  change Pi.Lex (fun x y : Fin (v + 1) => y < x) (· < ·) a.exponent b.exponent
  refine ⟨c, ?_, ?_⟩
  · intro l hl
    unfold exponent
    apply congrArg Finset.card
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hj : j < i
    · rw [earlier j hj]
    · have hnotA : a.factor j ≠ l := ne_of_lt ((tailA (le_of_not_gt hj)).trans hl)
      have hnotB : b.factor j ≠ l := ne_of_lt ((tailB (le_of_not_gt hj)).trans_lt hl)
      simp [hnotA, hnotB]
  · unfold exponent
    apply Finset.card_lt_card
    apply lt_of_le_not_ge
    · intro j hj
      have hac := (Finset.mem_filter.mp hj).2
      have hearly : j < i := by
        by_contra hn
        exact (ne_of_lt (tailA (le_of_not_gt hn))) hac
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (earlier j hearly).symm.trans hac⟩
    · intro hback
      have hB : i ∈ Finset.univ.filter (fun j => b.factor j = c) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      exact (ne_of_lt smaller) ((Finset.mem_filter.mp (hback hB)).2)

/-- The factor-list model gives precisely the manuscript's exponent colex
order: at the largest variable on which the multiplicities differ,
the smaller multiplicity comes first. -/
theorem lt_iff_colex_exponents {a b : Monomial v k} :
    a < b ↔ toColex a.exponent < toColex b.exponent := by
  constructor
  · exact colex_exponents_of_lt
  · intro h
    by_contra hn
    rcases lt_or_eq_of_le (le_of_not_gt hn) with hba | hba
    · exact lt_asymm h (colex_exponents_of_lt hba)
    · subst b
      exact lt_irrefl _ h

theorem eq_of_exponents_eq {a b : Monomial v k} (h : a.exponent = b.exponent) : a = b := by
  rcases lt_trichotomy a b with hab | hab | hba
  · have := lt_iff_colex_exponents.mp hab
    rw [h] at this
    exact (lt_irrefl _ this).elim
  · exact hab
  · have := lt_iff_colex_exponents.mp hba
    rw [h] at this
    exact (lt_irrefl _ this).elim

private theorem count_ofFn_eq_fiber_card {α : Type*} [DecidableEq α] {n : ℕ}
    (f : Fin n → α) (letter : α) :
    (List.ofFn f).count letter = (Finset.univ.filter fun i => f i = letter).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.count_cons, ih]
    simp only [Finset.card_filter, Fin.sum_univ_succ, beq_iff_eq, add_comm]

private theorem factorDivides_iff_sublist {p : Monomial v r} {w : Monomial v D} :
    FactorDivides p w ↔ List.Sublist (List.ofFn p.factor) (List.ofFn w.factor) := by
  rw [List.sublist_iff_exists_fin_orderEmbedding_get_eq]
  let eP := Fin.castOrderIso (List.length_ofFn (f := p.factor))
  let eW := Fin.castOrderIso (List.length_ofFn (f := w.factor))
  have pGet (i : Fin (List.ofFn p.factor).length) :
      (List.ofFn p.factor).get i = p.factor (eP i) := by
    exact List.get_ofFn p.factor i
  have wGet (i : Fin (List.ofFn w.factor).length) :
      (List.ofFn w.factor).get i = w.factor (eW i) := by
    exact List.get_ofFn w.factor i
  constructor
  · rintro ⟨e, he, same⟩
    let embedded : Fin (List.ofFn p.factor).length ↪o Fin (List.ofFn w.factor).length :=
      (eP.toOrderEmbedding.trans (OrderEmbedding.ofStrictMono e he)).trans eW.symm.toOrderEmbedding
    refine ⟨embedded, fun i => ?_⟩
    rw [pGet, wGet]
    change p.factor (eP i) = w.factor (eW (eW.symm (e (eP i))))
    rw [OrderIso.apply_symm_apply]
    exact same (eP i)
  · rintro ⟨e, same⟩
    let embedding : Fin r ↪o Fin D := (eP.symm.toOrderEmbedding.trans e).trans eW.toOrderEmbedding
    refine ⟨embedding, embedding.strictMono, fun i => ?_⟩
    have h := same (eP.symm i)
    rw [pGet, wGet, OrderIso.apply_symm_apply] at h
    exact h

/-- The ordered-subtuple relation is exactly ordinary monomial divisibility:
each exponent of the divisor is at most the corresponding exponent. -/
theorem factorDivides_iff_exponent_le {p : Monomial v r} {w : Monomial v D} :
    FactorDivides p w ↔ ∀ letter, p.exponent letter ≤ w.exponent letter := by
  rw [factorDivides_iff_sublist]
  constructor
  · intro h letter
    by_cases hmem : letter ∈ List.ofFn p.factor
    · simpa only [exponent, ← count_ofFn_eq_fiber_card] using List.subperm_ext_iff.mp h.subperm letter hmem
    · rw [exponent, ← count_ofFn_eq_fiber_card, List.count_eq_zero_of_not_mem hmem]
      exact Nat.zero_le _
  · intro h
    have covered : List.Subperm (List.ofFn p.factor) (List.ofFn w.factor) := List.subperm_ext_iff.mpr (fun letter _ => by
      simpa only [exponent, count_ofFn_eq_fiber_card] using h letter)
    have pSorted : (List.ofFn p.factor).Pairwise (· ≥ ·) :=
      List.pairwise_ofFn.mpr fun _ _ iLtJ => p.factor_antitone iLtJ.le
    have wSorted : (List.ofFn w.factor).Pairwise (· ≥ ·) :=
      List.pairwise_ofFn.mpr fun _ _ iLtJ => w.factor_antitone iLtJ.le
    have hsub := List.sublist_insertionSort' pSorted covered
    rwa [wSorted.insertionSort_eq] at hsub

end Monomial

open Monomial

/-- A lower shadow consists precisely of the degree-r monomials dividing an input. -/
def lowerShadow {v D : ℕ} (r : ℕ) (A : Set (Monomial v D)) : Set (Monomial v r) :=
  {p | ∃ w ∈ A, FactorDivides p w}

/-- R401 §5's filler-variable test, for every initial segment. -/
theorem mem_lowerShadow_iff_padLeast_mem {v r D : ℕ} (h : r ≤ D)
    {A : Set (Monomial v D)} (hA : IsLowerSet A) (p : Monomial v r) :
    p ∈ lowerShadow r A ↔ padLeast h p ∈ A := by
  constructor
  · rintro ⟨w, hw, hdiv⟩
    exact hA ((padLeast_le_iff h).mpr (le_largestFactors_of_factorDivides h hdiv)) hw
  · intro hp
    exact ⟨padLeast h p, hp, by simpa using largestFactors_divides h (padLeast h p)⟩

/-- R401 §2: lower shadows of colex initial segments are initial segments. -/
theorem lowerShadow_isLower {v r D : ℕ} (h : r ≤ D)
    {A : Set (Monomial v D)} (hA : IsLowerSet A) : IsLowerSet (lowerShadow r A) := by
  intro p q hpq hq
  rw [mem_lowerShadow_iff_padLeast_mem h hA] at hq ⊢
  exact hA (padLeast_mono h hpq) hq

/-- For a closed colex segment, its shadow ends at the largest divisor
of its terminal monomial. -/
theorem lowerShadow_Iic {v r D : ℕ} (h : r ≤ D) (w : Monomial v D) :
    lowerShadow r (Set.Iic w) = Set.Iic (largestFactors h w) := by
  ext p
  exact (mem_lowerShadow_iff_padLeast_mem h (isLowerSet_Iic w) p).trans (padLeast_le_iff h)

/-- The capacity formulation: a prefix has all its r-divisors in a lower
segment if and only if the largest divisor of each term lies in it. -/
theorem lowerShadow_subset_iff_largestFactors {v r D : ℕ}
    (h : r ≤ D) (A : Set (Monomial v D))
    {B : Set (Monomial v r)} (hB : IsLowerSet B) :
    lowerShadow r A ⊆ B ↔ A ⊆ largestFactors h ⁻¹' B := by
  constructor
  · intro hAB w hw
    exact hAB ⟨w, hw, largestFactors_divides h w⟩
  · intro hAB p hp
    obtain ⟨w, hw, hdiv⟩ := hp
    exact hB (le_largestFactors_of_factorDivides h hdiv) (hAB hw)

end

end ColexShadow

end KiwiLean.R401
