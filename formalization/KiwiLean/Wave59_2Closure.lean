import KiwiLean.Wave59_2

namespace KiwiLean.Wave59_2

open scoped BigOperators

theorem nestedCoeff_unique (t d : ℕ) (a : ℕ → ℚ)
    (ha : ∀ n, ∑ k ∈ Finset.range (n+1), (n.choose k : ℚ) * a k =
      ((n.choose t).choose d : ℚ)) : a = nestedCoeff t d := by
  apply chooseEval_injective
  funext n
  exact (ha n).trans (nestedCoeff_evaluates t d n).symm

theorem nestedCoeff_integral (t d k : ℕ) :
    ∃ z : ℤ, (z : ℚ) = nestedCoeff t d k := by
  classical
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have he := nestedCoeff_evaluates t d k
    unfold chooseEval at he
    rw [Finset.sum_range_succ] at he
    simp only [Nat.choose_self, Nat.cast_one, one_mul] at he
    let z (j : ℕ) : ℤ := if hj : j < k then Classical.choose (ih j hj) else 0
    have hz (j : ℕ) (hj : j < k) : (z j : ℚ) = nestedCoeff t d j := by
      dsimp [z]
      rw [dite_eq_left hj]
      exact Classical.choose_spec (ih j hj)
    refine ⟨((k.choose t).choose d : ℤ) -
      ∑ j ∈ Finset.range k, (k.choose j : ℤ) * z j, ?_⟩
    push_cast
    have hsum :
        (∑ j ∈ Finset.range k, (k.choose j : ℚ) * (z j : ℚ)) =
        ∑ j ∈ Finset.range k, (k.choose j : ℚ) * nestedCoeff t d j := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [hz j (Finset.mem_range.mp hj)]
    rw [hsum]
    linarith

theorem wave59_2_ranked_closure (t d : ℕ) (ht : 1 ≤ t) (hd : 1 ≤ d) :
    (∀ n, ∑ k ∈ Finset.range (n+1), (n.choose k : ℚ) * nestedCoeff t d k =
      ((n.choose t).choose d : ℚ)) ∧
    (∀ a : ℕ → ℚ,
      (∀ n, ∑ k ∈ Finset.range (n+1), (n.choose k : ℚ) * a k =
        ((n.choose t).choose d : ℚ)) → a = nestedCoeff t d) ∧
    (∀ k, ∃ z : ℤ, (z : ℚ) = nestedCoeff t d k) ∧
    LogConcave (coeffZ t d) := by
  refine ⟨nestedCoeff_evaluates t d, nestedCoeff_unique t d,
    nestedCoeff_integral t d, nestedCoeff_logConcave ht hd⟩

#print axioms nestedCoeff_unique
#print axioms nestedCoeff_integral
#print axioms wave59_2_ranked_closure

end KiwiLean.Wave59_2
