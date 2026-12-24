module

public import KiwiLean.R401.ColexMacaulay

@[expose] public section

/-!
# R401 §5: the exact capacity of the high-weight blocks

The m largest factors determine the block. Lifting a block prefix by
one grade is exactly the adjacent capacity already identified with
Macaulay raising. Keeping the whole lifted prefix (not merely its
size) makes iteration and the lower shadow bound explicit. No Hilbert
growth theorem is used: numerical adjacent growth is an input.
-/

namespace KiwiLean.R401.ColexCompressionCapacity

open ColexShadow Monomial

noncomputable section

variable {v r m l D : ℕ}

/-- Constant terms give one distinct degree-k monomial per letter,
provided that the degree is positive. -/
theorem letters_le_card_monomials (v : ℕ) {k : ℕ} (positive : 0 < k) :
    v+1 ≤ Fintype.card (Monomial v k) := by
  let constTerm : Fin (v+1) → Monomial v k := fun a =>
    ⟨toLex (fun _ => a), fun _ _ _ => le_rfl⟩
  have inj : Function.Injective constTerm := by
    intro a b eq
    exact congrArg (fun w : Monomial v k => w.factor ⟨0,positive⟩) eq
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective constTerm inj

/-- Numerical Macaulay raising is monotone, proved by realizing both
arguments as actual prefixes in a sufficiently large finite alphabet. -/
theorem macaulayRaise_monotone {k : ℕ} (positive : 0 < k) : Monotone (macaulayRaise k) := by
  intro a b ab
  cases k with
  | zero => omega
  | succ j =>
    let v := b
    have enough : b ≤ Fintype.card (Monomial v (j+1)) :=
      (Nat.le_succ b).trans (letters_le_card_monomials v (Nat.zero_lt_succ j))
    rw [← adjacent_blockCapacity_eq_macaulayRaise (ab.trans enough),
      ← adjacent_blockCapacity_eq_macaulayRaise enough]
    apply Finset.card_le_card
    intro w hw
    rw [mem_liftedBlocks, mem_initialPrefix] at hw ⊢
    exact hw.trans_le ab

theorem liftedBlocks_self (B : Finset (Monomial v m)) : liftedBlocks le_rfl B = B := by
  ext w
  rw [mem_liftedBlocks, show largestFactors le_rfl w = w by
    apply Monomial.ext
    intro i
    rfl]

/-- Lifting the first r-blocks through an intermediate degree does
not change which terms they contain. -/
theorem liftedBlocks_trans (rm : r ≤ m) (ml : m ≤ l) (B : Finset (Monomial v r)) :
    liftedBlocks ml (liftedBlocks rm B) = liftedBlocks (rm.trans ml) B := by
  ext w
  rw [mem_liftedBlocks, mem_liftedBlocks, mem_liftedBlocks]
  rfl

theorem blockCapacity_self (s : ℕ) (room : s ≤ Fintype.card (Monomial v m)) :
    blockCapacity (v := v) (le_rfl : m ≤ m) s = s := by
  rw [blockCapacity,liftedBlocks_self,card_initialPrefix room]

/-- The next full lifting is Macaulay raising of the previous capacity,
using the fact that the previous lifted set is itself a colex prefix. -/
theorem blockCapacity_succ (ml : m ≤ l) (positive : 0 < l) (s : ℕ) :
    blockCapacity (v := v) (ml.trans (Nat.le_succ l)) s =
      macaulayRaise l (blockCapacity (v := v) ml s) := by
  cases l with
  | zero => omega
  | succ k =>
    let C := liftedBlocks ml (initialPrefix v m s)
    have CLow : IsLowerSet (C : Set (Monomial v (k+1))) :=
      liftedBlocks_lower ml (initialPrefix_lower v m s)
    have asPrefix : C = initialPrefix v (k+1) C.card := lowerFinset_eq_initialPrefix CLow
    change (liftedBlocks (ml.trans (Nat.le_succ (k+1))) (initialPrefix v m s)).card =
      macaulayRaise (k+1) C.card
    rw [← liftedBlocks_trans ml (Nat.le_succ (k+1))]
    change (liftedBlocks (Nat.le_succ (k+1)) C).card = macaulayRaise (k+1) C.card
    calc
      _ = (liftedBlocks (Nat.le_succ (k+1)) (initialPrefix v (k+1) C.card)).card :=
        congrArg (fun C' => (liftedBlocks (Nat.le_succ (k+1)) C').card) asPrefix
      _ = _ := adjacent_blockCapacity_eq_macaulayRaise (Finset.card_le_univ C)

/-- The first x_m full blocks fit the specified number of terms at
each high weight, given exactly the certificate's adjacent growth. -/
theorem profile_le_blockCapacity {m D : ℕ} (mPos : 0 < m)
    (x : ℕ → ℕ) (room : x m ≤ Fintype.card (Monomial v m))
    (growth : ∀ l, 0 < l → l < D → x (l+1) ≤ macaulayRaise l (x l)) :
    ∀ l (ml : m ≤ l), l ≤ D → x l ≤ blockCapacity (v := v) ml (x m) := by
  intro l ml
  induction l, ml using Nat.le_induction with
  | base =>
    intro _
    rw [blockCapacity_self _ room]
  | succ l ml ih =>
    intro lD
    have lp : 0 < l := mPos.trans_le ml
    rw [blockCapacity_succ ml lp]
    exact (growth l lp (by omega)).trans (macaulayRaise_monotone lp (ih (by omega)))

theorem lowerShadowFinset_self (B : Finset (Monomial v m))
    (lower : IsLowerSet (B : Set (Monomial v m))) : lowerShadowFinset m B = B := by
  ext w
  rw [mem_lowerShadowFinset, mem_lowerShadow_iff_padLeast_mem le_rfl lower,
    show padLeast le_rfl w = w by
      apply Monomial.ext
      intro i
      exact factor_pad_below le_rfl w 0 _ i i.isLt]
  rfl

/-- If the degree-m prefix has at most x_m terms, each of its lower
shadows has at most x_l terms by inverse Macaulay and the same
adjacent growth. Degree zero uses precisely x_0=1. -/
theorem lower_shadow_le_profile (B : Finset (Monomial v m))
    (lower : IsLowerSet (B : Set (Monomial v m)))
    (x : ℕ → ℕ) (zero : x 0 = 1) (top : B.card ≤ x m)
    (growth : ∀ l, 0 < l → l < m → x (l+1) ≤ macaulayRaise l (x l)) :
    ∀ l, l ≤ m → (lowerShadowFinset l B).card ≤ x l := by
  have reverse (distance : ℕ) :
      ∀ l, l ≤ m → m-l = distance → (lowerShadowFinset l B).card ≤ x l := by
    induction distance with
    | zero =>
      intro l lm distance
      have eq : l = m := by omega
      subst l
      rw [lowerShadowFinset_self B lower]
      exact top
    | succ distance ih =>
      intro l lm steps
      cases l with
      | zero =>
        rw [zero]
        calc
          _ ≤ Fintype.card (Monomial v 0) := Finset.card_le_univ _
          _ = 1 := by simp [card_monomial]
      | succ k =>
        let A := initialPrefix v m B.card
        have next : (lowerShadowFinset (k+2) B).card ≤ x (k+2) :=
          ih (k+2) (by omega) (by omega)
        have Aeq : A = B := (lowerFinset_eq_initialPrefix lower).symm
        have least := shadow_initialPrefix_isLeast_macaulay (v := v) (k := k) (M := B.card)
          (by omega : k+2 ≤ m)
        change IsLeast {s : ℕ | (lowerShadowFinset (k+2) A).card ≤ macaulayRaise (k+1) s}
          (lowerShadowFinset (k+1) A).card at least
        rw [Aeq] at least
        exact least.2 ((next.trans (growth (k+1) (by omega) (by omega))) :
          (lowerShadowFinset (k+2) B).card ≤ macaulayRaise (k+1) (x (k+1)))
  intro l lm
  exact reverse (m-l) l lm rfl

end

end KiwiLean.R401.ColexCompressionCapacity
