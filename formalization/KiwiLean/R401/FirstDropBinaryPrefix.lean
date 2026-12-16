import KiwiLean.R401.ColexTailBlock
import KiwiLean.R401.ColexMacaulay

/-!
# R401 §7: the actual binary colex prefix at the first drop

For a full degree-D alphabet with at least two letters, the first q ≤ D+1
terms are exactly the binary terms of weights 0 through q-1. Their degree-l
shadow has exactly the weights 0 through min(l,q-1), in the same alphabet.
This checks the literal monomial step behind q* = i+3; it is independent
of the general adjacent-drop minimization.
-/

namespace KiwiLean.R401.FirstDropBinaryPrefix

open Set Finset
open ColexShadow Monomial ColexTailBlock

noncomputable section

private def binaryTerm {v D : ℕ} (k : ℕ) (fits : k ≤ D) : Monomial (v+1) D :=
  fillTail (0 : Fin v → ℕ) k (by simp [tailDegree]) fits

@[simp] private theorem binaryTerm_tail {v D : ℕ} (k : ℕ) (fits : k ≤ D) :
    tailExponent (binaryTerm (v := v) k fits) = 0 := by simp [binaryTerm]

@[simp] private theorem binaryTerm_weight {v D : ℕ} (k : ℕ) (fits : k ≤ D) :
    (binaryTerm (v := v) k fits).weight = k := by simp [binaryTerm]

private def binaryEmbedding {v D q : ℕ} (fit : q ≤ D+1) : Fin q ↪ Monomial (v+1) D where
  toFun k := binaryTerm k.val (Nat.lt_succ_iff.mp (k.isLt.trans_le fit))
  inj' := by
    intro a b eq
    apply Fin.ext
    simpa only [binaryTerm_weight] using congrArg Monomial.weight eq

/-- The q terms using only the two least letters and of weights below q. -/
private def binaryPrefix {v D q : ℕ} (fit : q ≤ D+1) : Finset (Monomial (v+1) D) :=
  Finset.univ.map (binaryEmbedding fit)

@[simp] private theorem binaryPrefix_card {v D q : ℕ} (fit : q ≤ D+1) :
    (binaryPrefix (v := v) fit).card = q := by simp [binaryPrefix]

private theorem mem_binaryPrefix {v D q : ℕ} (fit : q ≤ D+1) (w : Monomial (v+1) D) :
    w ∈ binaryPrefix fit ↔ tailExponent w = 0 ∧ w.weight < q := by
  unfold binaryPrefix
  rw [Finset.mem_map]
  constructor
  · rintro ⟨k, -, rfl⟩
    have fits : k.val ≤ D := Nat.lt_succ_iff.mp (k.isLt.trans_le fit)
    change tailExponent (binaryTerm (v := v) k.val fits) = 0 ∧
      (binaryTerm (v := v) k.val fits).weight < q
    simp only [binaryTerm_tail, binaryTerm_weight, true_and]
    exact k.isLt
  · rintro ⟨tail, weight⟩
    have fits : w.weight ≤ D := Nat.lt_succ_iff.mp (weight.trans_le fit)
    refine ⟨⟨w.weight, weight⟩, Finset.mem_univ _, ?_⟩
    apply term_eq_of_tail_weight
    · change tailExponent (binaryTerm w.weight fits) = tailExponent w
      exact (binaryTerm_tail _ _).trans tail.symm
    · change (binaryTerm (v := v) w.weight fits).weight = w.weight
      simp only [binaryTerm_weight]

private theorem not_tail_below_zero {v : ℕ} (a : Fin v → ℕ) :
    ¬ (toColex a < toColex (0 : Fin v → ℕ)) := by
  rintro ⟨j, -, lt⟩
  exact (Nat.not_lt_zero _) lt

private theorem binaryPrefix_lower {v D q : ℕ} (fit : q ≤ D+1) :
    IsLowerSet (binaryPrefix (v := v) fit : Set (Monomial (v+1) D)) := by
  intro b a hab hb
  have hbm := (mem_binaryPrefix fit b).1 hb
  apply (mem_binaryPrefix fit a).2
  rcases lt_or_eq_of_le hab with hlt | rfl
  · rcases term_lt_iff_tail_lt_or_weight.1 hlt with tails | ⟨same, lighter⟩
    · rw [hbm.1] at tails
      exact (not_tail_below_zero (tailExponent a) tails).elim
    · exact ⟨same.trans hbm.1, lighter.trans hbm.2⟩
  · exact hbm

private theorem binaryPrefix_eq_initialPrefix {v D q : ℕ} (fit : q ≤ D+1) :
    binaryPrefix (v := v) fit = initialPrefix (v+1) D q := by
  rw [lowerFinset_eq_initialPrefix (binaryPrefix_lower fit), binaryPrefix_card]

/-- A prefix of q terms that fits in the two least letters also fits in
the original finite alphabet, with the exact prefix cardinal. -/
theorem binary_initialPrefix_card {v D q : ℕ} (fit : q ≤ D+1) :
    (initialPrefix (v+1) D q).card = q := by
  rw [← binaryPrefix_eq_initialPrefix fit, binaryPrefix_card]

private theorem zero_tail_of_divides {v l D : ℕ} {p : Monomial (v+1) l} {w : Monomial (v+1) D}
    (divides : FactorDivides p w) (tail : tailExponent w = 0) : tailExponent p = 0 := by
  funext j
  have smaller := factorDivides_iff_exponent_le.1 divides j.succ.succ
  have vanish := congrFun tail j
  change w.exponent j.succ.succ = 0 at vanish
  change p.exponent j.succ.succ = 0
  omega

private theorem weight_le_of_divides_zero_tails {v l D : ℕ}
    {p : Monomial (v+1) l} {w : Monomial (v+1) D}
    (divides : FactorDivides p w) (pt : tailExponent p = 0) (wt : tailExponent w = 0) :
    p.weight ≤ w.weight := by
  rw [weight_eq_first_add_tail p, weight_eq_first_add_tail w, pt, wt]
  exact Nat.add_le_add_right (factorDivides_iff_exponent_le.1 divides _) _

private theorem binaryTerm_divides {v l D k : ℕ} (lD : l ≤ D) (fit : k ≤ l) :
    FactorDivides (binaryTerm (v := v) k fit) (binaryTerm k (fit.trans lD)) := by
  apply factorDivides_iff_exponent_le.2
  intro j
  induction j using Fin.cases with
  | zero => simp only [binaryTerm, exponent_fillTail, Fin.cases_zero]; omega
  | succ j =>
      induction j using Fin.cases with
      | zero => simp only [binaryTerm, exponent_fillTail, Fin.cases_succ, Fin.cases_zero, le_refl]
      | succ j => simp only [binaryTerm, exponent_fillTail, Fin.cases_succ, le_refl]

private theorem mem_shadow_binaryPrefix {v l D q : ℕ} (lD : l ≤ D) (fit : q ≤ D+1)
    (p : Monomial (v+1) l) :
    p ∈ lowerShadowFinset l (binaryPrefix fit) ↔ tailExponent p = 0 ∧ p.weight < q := by
  rw [mem_lowerShadowFinset]
  constructor
  · rintro ⟨w, hw, divides⟩
    obtain ⟨wt, ww⟩ := (mem_binaryPrefix fit w).1 hw
    have pt := zero_tail_of_divides divides wt
    exact ⟨pt, (weight_le_of_divides_zero_tails divides pt wt).trans_lt ww⟩
  · rintro ⟨tail, light⟩
    have pl : p.weight ≤ l := term_weight_le_degree p
    let w : Monomial (v+1) D := binaryTerm p.weight (pl.trans lD)
    refine ⟨w, (mem_binaryPrefix fit w).2 ⟨binaryTerm_tail _ _, by simpa [w] using light⟩, ?_⟩
    have pe : p = binaryTerm p.weight pl := by
      apply term_eq_of_tail_weight
      · exact tail.trans (binaryTerm_tail _ _).symm
      · exact (binaryTerm_weight _ _).symm
    have divides : FactorDivides (binaryTerm p.weight pl) w := binaryTerm_divides lD pl
    rwa [← pe] at divides

/-- Exact published shadow count, before substituting q=i+3. -/
theorem binary_initialPrefix_shadow_card {v l D q : ℕ} (lD : l ≤ D) (fit : q ≤ D+1) :
    (lowerShadowFinset l (initialPrefix (v+1) D q)).card = min (l+1) q := by
  have rfit : min (l+1) q ≤ l+1 := min_le_left _ _
  have exactShadow :
      lowerShadowFinset l (binaryPrefix (v := v) fit) = binaryPrefix rfit := by
    ext p
    rw [mem_shadow_binaryPrefix lD fit, mem_binaryPrefix rfit, lt_min_iff]
    constructor
    · rintro ⟨tail, hq⟩
      exact ⟨tail, Nat.lt_succ_of_le (term_weight_le_degree p), hq⟩
    · rintro ⟨tail, -, hq⟩
      exact ⟨tail, hq⟩
  rw [← binaryPrefix_eq_initialPrefix (v := v) fit, exactShadow, binaryPrefix_card]

/-- The first possible q with positive adjacent gain is exactly i+3.
The feasible prefix fits in every finite alphabet with two letters. -/
theorem first_strict_binary_cutoff {v D i : ℕ} (room : i+2 ≤ D) :
    IsLeast
      {q : ℕ | 0 < q ∧ q ≤ Fintype.card (Monomial (v+1) D) ∧
        (lowerShadowFinset (i+1) (initialPrefix (v+1) D q)).card < q}
      (i+3) := by
  have fits : i+3 ≤ D+1 := by omega
  have shadowDegree : i+1 ≤ D := by omega
  have got : i+3 ≤ Fintype.card (Monomial (v+1) D) := by
    have h := Finset.card_le_univ (s := initialPrefix (v+1) D (i+3))
    rwa [binary_initialPrefix_card fits] at h
  refine ⟨⟨by omega, got, ?_⟩, ?_⟩
  · rw [binary_initialPrefix_shadow_card shadowDegree fits, min_eq_left (by omega)]
    omega
  · intro q hq
    by_contra! tooFew
    have small : q ≤ D+1 := by omega
    have drop := hq.2.2
    rw [binary_initialPrefix_shadow_card shadowDegree small, min_eq_right (by omega)] at drop
    exact (lt_irrefl _) drop

end

end KiwiLean.R401.FirstDropBinaryPrefix
