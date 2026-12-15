import KiwiLean.R400.AlternatingBlockLength
import Mathlib.Data.List.SplitBy
import Mathlib.Data.List.TakeWhile

/-!
# R400: from a literal cyclic word to alternating paired blocks

Rotate the word to begin on the A side and end on the B side. Splitting
at changes of side then produces homogeneous signed runs: inside one
side a change of sign would cancel adjacent inverse letters. The runs
alternate, so they can be paired. Length, both exponent sums, and the
actual integer trace are preserved by the rotations.
-/

namespace KiwiLean.R400

/-- The two runs of a letter and its inverse belong to the same side. -/
def Letter.isASide : Letter → Bool
  | .A | .Ainv => true
  | .B | .Binv => false

private abbrev NoInverseNeighbors (a b : Letter) : Prop := b ≠ a.inverse

private theorem noInverse_on_same_side_eq {a b : Letter}
    (sameSide : a.isASide = b.isASide) (allowed : NoInverseNeighbors a b) : a = b := by
  cases a <;> cases b <;> simp [Letter.isASide, NoInverseNeighbors, Letter.inverse] at *

/-- Moving a prefix to the end preserves the actual cyclic
no-inverse-neighbor condition. -/
theorem cyclicallyReduced_swap_append (left right : Word)
    (reduced : CyclicallyReduced (left ++ right)) : CyclicallyReduced (right ++ left) := by
  cases left with
  | nil => simpa using reduced
  | cons a as =>
    cases right with
    | nil => simpa using reduced
    | cons b bs =>
      have whole : ((a :: as) ++ ((b :: bs) ++ [a])).IsChain NoInverseNeighbors := by
        simpa [CyclicallyReduced, NoInverseNeighbors, List.append_assoc] using reduced
      have prefixChain : (a :: as).IsChain NoInverseNeighbors := whole.left_of_append
      have suffixWithSeam : ((b :: bs) ++ [a]).IsChain NoInverseNeighbors :=
        whole.right_of_append
      have suffixChain : (b :: bs).IsChain NoInverseNeighbors := suffixWithSeam.left_of_append
      have switched : ((b :: bs) ++ (a :: as)).IsChain NoInverseNeighbors := by
        refine suffixChain.append prefixChain (fun x hx y hy => ?_)
        apply (List.isChain_append.1 suffixWithSeam).2.2 x hx y
        simpa using hy
      have linearOriginal : ((a :: as) ++ (b :: bs)).IsChain NoInverseNeighbors := by
        exact (show (((a :: as) ++ (b :: bs)) ++ [a]).IsChain NoInverseNeighbors by
          simpa only [List.append_assoc] using whole).left_of_append
      have closing : (((b :: bs) ++ (a :: as)) ++ [b]).IsChain NoInverseNeighbors := by
        refine switched.append (List.isChain_singleton b) (fun x hx y hy => ?_)
        rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hx
        apply (List.isChain_append.1 linearOriginal).2.2 x hx y
        simpa using hy
      simpa [CyclicallyReduced, NoInverseNeighbors] using closing

private theorem trace_swap_append (left right : Word) :
    (wordMatrix (right ++ left)).trace = (wordMatrix (left ++ right)).trace := by
  rw [wordMatrix_append, wordMatrix_append, Matrix.trace_mul_comm]

private structure BERotatedWord (word : Word) where
  arranged : Word
  reduced : CyclicallyReduced arranged
  length_eq : arranged.length = word.length
  countA_eq : exponentA arranged = exponentA word
  countB_eq : exponentB arranged = exponentB word
  trace_eq : (wordMatrix arranged).trace = (wordMatrix word).trace
  nonempty : arranged ≠ []
  headA : (arranged.head nonempty).isASide = true
  lastB : (arranged.getLast nonempty).isASide = false

private theorem exists_be_arranged_word (word : Word) (reduced : CyclicallyReduced word)
    (hasA : Letter.A ∈ word) (hasB : Letter.B ∈ word) : Nonempty (BERotatedWord word) := by
  obtain ⟨left, right, split⟩ := List.append_of_mem hasB
  let u : Word := (Letter.B :: right) ++ left
  have reduceU : CyclicallyReduced u := by
    apply cyclicallyReduced_swap_append
    simpa only [← split] using reduced
  have aInU : Letter.A ∈ u := by
    rw [split, List.mem_append] at hasA
    exact List.mem_append.mpr (Or.comm.mp hasA)
  let before : Word := u.takeWhile (fun a => !a.isASide)
  let after : Word := u.dropWhile (fun a => !a.isASide)
  have splice : before ++ after = u := List.takeWhile_append_dropWhile
  have beforeExists : before ≠ [] := by
    simp [before, u, Letter.isASide]
  have aNotBefore : Letter.A ∉ before := by
    intro inBefore
    have side := List.mem_takeWhile_imp inBefore
    simp [Letter.isASide] at side
  have aInAfter : Letter.A ∈ after := by
    have aInSplice : Letter.A ∈ before ++ after := by rw [splice]; exact aInU
    exact (List.mem_append.mp aInSplice).resolve_left aNotBefore
  have afterExists : after ≠ [] := List.ne_nil_of_mem aInAfter
  let v := after ++ before
  have vExists : v ≠ [] := List.append_ne_nil_of_right_ne_nil _ beforeExists
  have reduceV : CyclicallyReduced v := by
    apply cyclicallyReduced_swap_append
    rwa [splice]
  refine ⟨⟨v, reduceV, ?_, ?_, ?_, ?_, vExists, ?_, ?_⟩⟩
  · calc
      v.length = (before ++ after).length := by simp [v, add_comm]
      _ = u.length := congrArg List.length splice
      _ = word.length := by
        rw [split]
        simp only [u, List.length_append, List.length_cons]
        omega
  · calc
      exponentA v = exponentA (before ++ after) := by simp [v, exponentA_append, add_comm]
      _ = exponentA u := congrArg exponentA splice
      _ = exponentA word := by
        rw [split]
        change exponentA ((Letter.B :: right) ++ left) = _
        rw [exponentA_append, exponentA_append, add_comm]
  · calc
      exponentB v = exponentB (before ++ after) := by simp [v, exponentB_append, add_comm]
      _ = exponentB u := congrArg exponentB splice
      _ = exponentB word := by
        rw [split]
        change exponentB ((Letter.B :: right) ++ left) = _
        rw [exponentB_append, exponentB_append, add_comm]
  · exact (trace_swap_append before after).trans
      ((congrArg (fun w => (wordMatrix w).trace) splice).trans
       ((trace_swap_append left (Letter.B :: right)).trans
        (congrArg (fun w => (wordMatrix w).trace) split.symm)))
  · have side := List.head_dropWhile_not (fun a : Letter => !a.isASide) afterExists
    change (!(after.head afterExists).isASide) = false at side
    have eq : v.head vExists = after.head afterExists := List.head_append_of_ne_nil afterExists
    rw [eq]
    simpa only [Bool.not_eq_false_eq_eq_true] using side
  · have side := List.mem_takeWhile_imp (List.getLast_mem beforeExists)
    change (!(before.getLast beforeExists).isASide) = true at side
    have eq : v.getLast vExists = before.getLast beforeExists :=
      List.getLast_append_of_ne_nil _ beforeExists
    rw [eq]
    exact Bool.eq_false_of_not_eq_true' side

private def sameSide (a b : Letter) : Bool := a.isASide == b.isASide

private def runHead (run : Word) : Letter := run.headD .A

private def runSide (run : Word) : Bool := (runHead run).isASide

private def runExponent (run : Word) : ℤ :=
  match runHead run with
  | .A | .B => (run.length : ℤ)
  | .Ainv | .Binv => -(run.length : ℤ)

private def interpretedRun (run : Word) : Word :=
  if runSide run then signedARun (runExponent run) else signedBRun (runExponent run)

private theorem runHead_eq_head {run : Word} (nonempty : run ≠ []) :
    runHead run = run.head nonempty := by
  simp [runHead, List.head?_eq_some_head nonempty]

private theorem sameSideRun_replicate (run : Word) (nonempty : run ≠ [])
    (sideChain : run.IsChain (fun a b => sameSide a b))
    (reduced : run.IsChain NoInverseNeighbors) :
    run = List.replicate run.length (runHead run) := by
  have consistent : run.IsChain (· = ·) := by
    rw [List.isChain_iff_getElem] at sideChain reduced ⊢
    intro i nextIn
    apply noInverse_on_same_side_eq _ (reduced i nextIn)
    simpa [sameSide] using sideChain i nextIn
  exact List.isChain_eq_iff_eq_replicate.mp consistent (runHead run)
    (by rw [runHead_eq_head nonempty]; exact List.head_mem_head? nonempty)

private theorem interpretedRun_of_replicate {run : Word} (nonempty : run ≠ [])
    (replicate : run = List.replicate run.length (runHead run)) :
    interpretedRun run = run ∧ runExponent run ≠ 0 := by
  have lengthPositive : 0 < (run.length : ℤ) := by
    exact_mod_cast List.length_pos_of_ne_nil nonempty
  have magnitude : (-(run.length : ℤ)).natAbs = run.length := by simp
  have showsReplicate : interpretedRun run = List.replicate run.length (runHead run) := by
    cases head : runHead run <;>
      simp [interpretedRun, runSide, runExponent, signedARun, signedBRun, head,
        Letter.isASide, lengthPositive.le, nonempty, magnitude]
  refine ⟨showsReplicate.trans replicate.symm, ?_⟩
  cases head : runHead run <;> simp [runExponent, head, nonempty]

private theorem pair_and_interpret_runs (runs : List Word)
    (alternate : runs.IsChain (fun a b => runSide a ≠ runSide b))
    (firstA : ∀ a ∈ runs.head?, runSide a = true)
    (lastB : ∀ b ∈ runs.getLast?, runSide b = false)
    (valid : ∀ r ∈ runs, interpretedRun r = r ∧ runExponent r ≠ 0) :
    ∃ blocks : List (ℤ × ℤ), wordFromAlternatingBlocks blocks = runs.flatten ∧
      ∀ p ∈ blocks, p.1 ≠ 0 ∧ p.2 ≠ 0 := by
  induction runs using List.twoStepInduction with
  | nil => exact ⟨[], rfl, by simp⟩
  | singleton r =>
    have hA := firstA r (by simp)
    have hB := lastB r (by simp)
    simp_all
  | cons_cons a b rest ih _ =>
    have aA : runSide a = true := firstA a (by simp)
    have phase : runSide a ≠ runSide b := (List.isChain_cons_cons.mp alternate).1
    have bB : runSide b = false := by
      rw [aA] at phase
      exact Bool.eq_false_of_not_eq_true (Ne.symm phase)
    have chainTail : rest.IsChain (fun a b => runSide a ≠ runSide b) := alternate.tail.tail
    have restFirstA (c : Word) (first : c ∈ rest.head?) : runSide c = true := by
      have notSame := (List.isChain_cons.mp alternate.tail).1 c first
      rw [bB] at notSame
      cases side : runSide c
      · exact (notSame side.symm).elim
      · rfl
    have restLastB (c : Word) (last : c ∈ rest.getLast?) : runSide c = false := by
      cases rest with
      | nil => simp at last
      | cons base more =>
        apply lastB c
        simpa only [List.getLast?_cons_cons] using last
    obtain ⟨blocks, flattened, exponents⟩ := ih chainTail restFirstA restLastB
      (fun r member => valid r (by simp [member]))
    obtain ⟨castA, positiveA⟩ := valid a (by simp)
    obtain ⟨castB, positiveB⟩ := valid b (by simp)
    have aBlock : signedARun (runExponent a) = a := by simpa [interpretedRun, aA] using castA
    have bBlock : signedBRun (runExponent b) = b := by simpa [interpretedRun, bB] using castB
    refine ⟨(runExponent a, runExponent b) :: blocks, ?_, ?_⟩
    · change (signedARun (runExponent a) ++ signedBRun (runExponent b)) ++
        wordFromAlternatingBlocks blocks = a ++ (b ++ rest.flatten)
      rw [aBlock, bBlock, flattened, List.append_assoc]
    · intro p member
      rcases List.mem_cons.mp member with equal | tail
      · subst p
        exact ⟨positiveA, positiveB⟩
      · exact exponents p tail

private theorem be_arranged_word_has_blocks {word : Word} (data : BERotatedWord word) :
    ∃ blocks : List (ℤ × ℤ), wordFromAlternatingBlocks blocks = data.arranged ∧
      ∀ p ∈ blocks, p.1 ≠ 0 ∧ p.2 ≠ 0 := by
  let runs := data.arranged.splitBy sameSide
  have noEmpty : [] ∉ runs := List.nil_notMem_splitBy sameSide _
  have allReduced : ∀ r ∈ runs, r.IsChain NoInverseNeighbors := by
    have linear := List.IsChain.left_of_append data.reduced
    exact ((List.isChain_flatten noEmpty).mp
      (show runs.flatten.IsChain NoInverseNeighbors by simpa [runs] using linear)).1
  have homogeneous (r : Word) (mem : r ∈ runs) : r = List.replicate r.length (runHead r) :=
    sameSideRun_replicate r (List.ne_nil_of_mem_splitBy mem)
      (List.isChain_of_mem_splitBy mem) (allReduced r mem)
  have lastSame (r : Word) (mem : r ∈ runs) (hn : r ≠ []) : r.getLast hn = runHead r := by
    have member : r.getLast hn ∈ List.replicate r.length (runHead r) := by
      rw [← homogeneous r mem]
      exact List.getLast_mem hn
    exact (List.mem_replicate.mp member).2
  have alternates : runs.IsChain (fun a b => runSide a ≠ runSide b) := by
    apply (List.isChain_getLast_head_splitBy sameSide data.arranged).imp_of_mem_imp
    intro a b aIn _ h same
    obtain ⟨aNE, bNE, separate⟩ := h
    rw [lastSame a aIn aNE, ← runHead_eq_head bNE] at separate
    change (runHead a).isASide = (runHead b).isASide at same
    simp [sameSide, same] at separate
  have runsNonempty : runs ≠ [] := List.splitBy_ne_nil.mpr data.nonempty
  have startsA (r : Word) (head : r ∈ runs.head?) : runSide r = true := by
    have headEq : runs.head runsNonempty = r := List.head_of_mem_head? head
    have anchorNE : runs.head runsNonempty ≠ [] :=
      List.ne_nil_of_mem_splitBy (List.head_mem runsNonempty)
    have anchor : runHead (runs.head runsNonempty) = data.arranged.head data.nonempty :=
      (runHead_eq_head anchorNE).trans (List.head_head_splitBy sameSide data.nonempty)
    change (runHead r).isASide = true
    exact (congrArg Letter.isASide ((congrArg runHead headEq.symm).trans anchor)).trans data.headA
  have endsB (r : Word) (last : r ∈ runs.getLast?) : runSide r = false := by
    have lastEq : runs.getLast runsNonempty = r := List.getLast_of_mem_getLast? last
    have anchorIn : runs.getLast runsNonempty ∈ runs := List.getLast_mem runsNonempty
    have anchorNE : runs.getLast runsNonempty ≠ [] := List.ne_nil_of_mem_splitBy anchorIn
    have anchor : runHead (runs.getLast runsNonempty) = data.arranged.getLast data.nonempty :=
      (lastSame _ anchorIn anchorNE).symm.trans
        (List.getLast_getLast_splitBy sameSide data.nonempty)
    change (runHead r).isASide = false
    exact (congrArg Letter.isASide ((congrArg runHead lastEq.symm).trans anchor)).trans data.lastB
  obtain ⟨blocks, flatten, nonzero⟩ := pair_and_interpret_runs runs alternates startsA endsB
    (fun r mem => interpretedRun_of_replicate (List.ne_nil_of_mem_splitBy mem) (homogeneous r mem))
  exact ⟨blocks, flatten.trans (List.flatten_splitBy sameSide _), nonzero⟩

/-- The actual ordinary-word length inequality in the scope needed by
Kiwi: a cyclically reduced word with positive unequal A and B exponent
sums. The equal-exponent boundary is not claimed. -/
theorem trace_length_bound_of_positive_unequal_word (word : Word)
    (reduced : CyclicallyReduced word) (positiveA : 0 < exponentA word)
    (positiveB : 0 < exponentB word) (different : exponentA word ≠ exponentB word) :
    2 * word.length ≤ (wordMatrix word).trace.natAbs := by
  have aIn : Letter.A ∈ word := by
    apply List.count_pos_iff.mp
    unfold exponentA at positiveA
    omega
  have bIn : Letter.B ∈ word := by
    apply List.count_pos_iff.mp
    unfold exponentB at positiveB
    omega
  obtain ⟨data⟩ := exists_be_arranged_word word reduced aIn bIn
  obtain ⟨blocks, arranged, nonzero⟩ := be_arranged_word_has_blocks data
  have unequal : exponentA (wordFromAlternatingBlocks blocks) ≠
      exponentB (wordFromAlternatingBlocks blocks) := by
    rw [arranged, data.countA_eq, data.countB_eq]
    exact different
  have bound := trace_length_bound_of_unequal_paired_blocks blocks nonzero unequal
  rwa [arranged, data.length_eq, data.trace_eq] at bound

end KiwiLean.R400
