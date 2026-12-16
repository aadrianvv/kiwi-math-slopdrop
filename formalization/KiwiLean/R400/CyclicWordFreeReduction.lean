import KiwiLean.R400.LambdaWordExistence

/-!
# R400: truly cyclically reduced representatives of the actual markings

An adjacent inverse pair is a backtracking path. If the inverse pair
straddles the initial position, move that position through the actual
free rotation first. Both operations preserve the two exponent sums,
and strong induction on word length gives the exact certificate's
cyclic reduction condition.
-/

set_option autoImplicit false

namespace KiwiLean.R400.CyclicWordFreeReduction

open unitInterval LambdaCompactReduction LambdaMarkedLoops LambdaWordMonodromy LambdaWordExistence
noncomputable section

private theorem letterLoop_inverse (y : ℝ) (hy : 1 ≤ y) (l : Letter) :
    letterLoop y hy l.inverse = (letterLoop y hy l).symm := by
  cases l <;> simp [Letter.inverse, letterLoop]

/-- Removing an adjacent inverse pair preserves the actual based
homotopy class, even with an arbitrary prefix and suffix. -/
theorem wordLoop_cancel_pair_homotopic (y : ℝ) (hy : 1 ≤ y)
    (left right : Word) (letter : Letter) :
    (wordLoop y hy (left ++ letter :: letter.inverse :: right)).Homotopic
      (wordLoop y hy (left ++ right)) := by
  have atHead : (wordLoop y hy (letter :: letter.inverse :: right)).Homotopic (wordLoop y hy right) := by
    let p := letterLoop y hy letter
    change (p.trans ((letterLoop y hy letter.inverse).trans (wordLoop y hy right))).Homotopic _
    rw [letterLoop_inverse]
    exact (Path.Homotopic.trans_assoc p p.symm _).symm.trans
      (((Path.Homotopic.trans_symm p).hcomp (Path.Homotopic.refl _)).trans (Path.Homotopic.refl_trans _))
  exact (wordLoop_append_homotopic y hy left _).trans
    (((Path.Homotopic.refl _).hcomp atHead).trans (wordLoop_append_homotopic y hy left right).symm)

private theorem pair_cancellation_exponents (left right : Word) (l : Letter) :
    exponentA (left ++ right) = exponentA (left ++ l :: l.inverse :: right) ∧
      exponentB (left ++ right) = exponentB (left ++ l :: l.inverse :: right) := by
  have zeroA : exponentA [l, l.inverse] = 0 := by cases l <;> decide
  have zeroB : exponentB [l, l.inverse] = 0 := by cases l <;> decide
  change exponentA (left ++ right) = exponentA (left ++ ([l, l.inverse] ++ right)) ∧
    exponentB (left ++ right) = exponentB (left ++ ([l, l.inverse] ++ right))
  simp only [exponentA_append, exponentB_append, zeroA, zeroB, zero_add, and_self]

private theorem exists_bad_pair_of_not_chain (word : Word)
    (notChain : ¬ word.IsChain (fun current next => next ≠ current.inverse)) :
    ∃ left right : Word, ∃ l : Letter, word = left ++ l :: l.inverse :: right := by
  rw [List.isChain_iff_forall_rel_of_append_cons_cons] at notChain
  push Not at notChain
  obtain ⟨l, m, left, right, decomposed, adjacent⟩ := notChain
  exact ⟨left, right, l, by rwa [adjacent] at decomposed⟩

private theorem shorten_unreduced_word (y : ℝ) (hy : 1 ≤ y) (word : Word)
    (bad : ¬ CyclicallyReduced word) :
    ∃ shorter : Word, shorter.length < word.length ∧
      exponentA shorter = exponentA word ∧ exponentB shorter = exponentB word ∧
      Nonempty (ClosedLoopHomotopy (wordLoop y hy shorter) (wordLoop y hy word)) := by
  by_cases within : word.IsChain (fun current next => next ≠ current.inverse)
  · cases word with
    | nil => simp [CyclicallyReduced] at bad
    | cons first tail =>
      rcases List.eq_nil_or_concat' tail with empty | ⟨middle, last, frame⟩
      · subst tail
        have fixed : first ≠ first.inverse := by cases first <;> decide
        simp [CyclicallyReduced, fixed] at bad
      · subst tail
        have seam : first = last.inverse := by
          by_contra notSeam
          apply bad
          change ((first :: (middle ++ [last])) ++ [first]).IsChain
            (fun current next => next ≠ current.inverse)
          refine List.isChain_append.mpr ⟨within, List.IsChain.singleton _, ?_⟩
          intro endLetter endMem startLetter startMem
          rw [List.getLast?_cons_of_ne_nil (by simp), List.getLast?_append] at endMem
          have endEq : last = endLetter := by simpa using endMem
          have startEq : first = startLetter := by simpa using startMem
          subst endLetter
          subst startLetter
          exact notSeam
        let original := first :: (middle ++ [last])
        have rotation : rotate original 1 = middle ++ last :: last.inverse :: [] := by
          simp [original, rotate, seam, List.append_assoc]
        have shorter : middle.length < original.length := by
          simp only [original, List.length_cons, List.length_append, List.length_nil]
          omega
        have exponents := pair_cancellation_exponents middle [] last
        rw [List.append_nil, ← rotation, exponentA_rotate, exponentB_rotate] at exponents
        have cancellation : (wordLoop y hy (rotate original 1)).Homotopic (wordLoop y hy middle) := by
          rw [rotation]
          simpa only [List.append_nil] using wordLoop_cancel_pair_homotopic y hy middle [] last
        exact ⟨middle, shorter, exponents.1, exponents.2,
          ⟨(Path.Homotopy.toClosedLoopHomotopy cancellation.symm.some).trans
            (wordLoop_rotate_free y hy original 1)⟩⟩
  · obtain ⟨left, right, letter, rfl⟩ := exists_bad_pair_of_not_chain word within
    have shorter : (left ++ right).length < (left ++ letter :: letter.inverse :: right).length := by
      simp only [List.length_append, List.length_cons]
      omega
    have exponents := pair_cancellation_exponents left right letter
    exact ⟨left ++ right, shorter, exponents.1, exponents.2,
      ⟨Path.Homotopy.toClosedLoopHomotopy (wordLoop_cancel_pair_homotopic y hy left right letter).symm.some⟩⟩

/-- A normalized marking of any marked word, keeping its two exact
signed exponent sums. This is free, not necessarily based, reduction. -/
theorem cyclically_reduce_preserving_exponents (y : ℝ) (hy : 1 ≤ y) (word : Word) :
    ∃ reduced : Word, CyclicallyReduced reduced ∧
      exponentA reduced = exponentA word ∧ exponentB reduced = exponentB word ∧
      Nonempty (ClosedLoopHomotopy (wordLoop y hy reduced) (wordLoop y hy word)) := by
  suffices inductionResult : ∀ n : ℕ, ∀ w : Word, w.length = n →
      ∃ reduced : Word, CyclicallyReduced reduced ∧
        exponentA reduced = exponentA w ∧ exponentB reduced = exponentB w ∧
        Nonempty (ClosedLoopHomotopy (wordLoop y hy reduced) (wordLoop y hy w)) from
    inductionResult word.length word rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro w measure
    by_cases reduced : CyclicallyReduced w
    · exact ⟨w, reduced, rfl, rfl,
        ⟨Path.Homotopy.toClosedLoopHomotopy (Path.Homotopy.refl (wordLoop y hy w))⟩⟩
    · obtain ⟨smaller, shorter, expA, expB, ⟨shortening⟩⟩ := shorten_unreduced_word y hy w reduced
      rw [measure] at shorter
      obtain ⟨normal, good, normalA, normalB, ⟨normalized⟩⟩ := ih _ shorter smaller rfl
      exact ⟨normal, good, normalA.trans expA, normalB.trans expB, ⟨normalized.trans shortening⟩⟩

/-- An arbitrary actual punctured loop has a free marking by a word
satisfying the exact `CyclicallyReduced` checker predicate. No claim
about the resulting word's exponent counts is implicit here. -/
theorem punctured_loop_has_cyclically_reduced_marking {x : PuncturedPlane} (γ : Path x x)
    (y : ℝ) (hy : 1 ≤ y) :
    ∃ word : Word, CyclicallyReduced word ∧ Nonempty (ClosedLoopHomotopy (wordLoop y hy word) γ) := by
  obtain ⟨word, ⟨marking⟩⟩ := punctured_loop_has_free_marked_word γ y hy
  obtain ⟨normal, reduced, _, _, ⟨normalized⟩⟩ := cyclically_reduce_preserving_exponents y hy word
  exact ⟨normal, reduced, ⟨normalized.trans marking⟩⟩

end

end KiwiLean.R400.CyclicWordFreeReduction
