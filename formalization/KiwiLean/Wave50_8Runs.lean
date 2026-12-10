module

public import Mathlib.Data.List.SplitBy
public import Mathlib.Data.List.Nodup

import Mathlib.Data.List.Flatten

/-!
# Maximal runs in the inverse word

A break is a consecutive pair of positions that do not share an edge in the
path of positions. Grouping the word at its breaks yields the maximal runs.
-/
@[expose] public section

namespace KiwiLean.Wave50_8

open List

/-- Adjacency in the path of positions. -/
def RunAdjacent (a b : ℕ) : Prop := a + 1 = b ∨ b + 1 = a

instance (a b : ℕ) : Decidable (RunAdjacent a b) :=
  inferInstanceAs (Decidable (a + 1 = b ∨ b + 1 = a))

/-- Count consecutive pairs that are not adjacent in the path of positions. -/
def breakCount : List ℕ → ℕ
  | a :: b :: rest => (if RunAdjacent a b then 0 else 1) + breakCount (b :: rest)
  | _ => 0

private def runTest (a b : ℕ) : Bool := decide (RunAdjacent a b)

private theorem splitBy_loop_length (rest : List ℕ) (a : ℕ)
    (current : List ℕ) (done : List (List ℕ)) :
    (List.splitBy.loop runTest rest a current done).length =
      done.length + breakCount (a :: rest) + 1 := by
  induction rest generalizing a current done with
  | nil => simp [List.splitBy.loop, breakCount]
  | cons b rest ih =>
    by_cases h : RunAdjacent a b
    · simp [List.splitBy.loop, runTest, h, ih, breakCount]
    · simp [List.splitBy.loop, runTest, h, ih, breakCount]
      omega

private theorem splitBy_length {word : List ℕ} (hw : word ≠ []) :
    (word.splitBy runTest).length = breakCount word + 1 := by
  cases word with
  | nil => contradiction
  | cons a rest => simpa [List.splitBy] using splitBy_loop_length rest a [] []

private theorem exists_longest_chunk {chunks : List (List ℕ)} (h : chunks ≠ []) :
    ∃ run ∈ chunks, ∀ chunk ∈ chunks, chunk.length ≤ run.length := by
  induction chunks with
  | nil => contradiction
  | cons a tail ih =>
    by_cases ht : tail = []
    · subst tail
      exact ⟨a, mem_cons_self, by simp⟩
    obtain ⟨r, hr, hrmax⟩ := ih ht
    by_cases hle : a.length ≤ r.length
    · refine ⟨r, mem_cons_of_mem a hr, ?_⟩
      intro c hc
      rcases mem_cons.mp hc with rfl | hc
      · exact hle
      · exact hrmax c hc
    · refine ⟨a, mem_cons_self, ?_⟩
      intro c hc
      rcases mem_cons.mp hc with rfl | hc
      · exact le_rfl
      · exact (hrmax c hc).trans (Nat.le_of_lt (Nat.lt_of_not_ge hle))

private theorem length_flatten_le (chunks : List (List ℕ)) (L : ℕ)
    (h : ∀ c ∈ chunks, c.length ≤ L) :
    chunks.flatten.length ≤ chunks.length * L := by
  induction chunks with
  | nil => simp
  | cons a tail ih =>
    have ha := h a mem_cons_self
    have ht := ih fun c hc => h c (mem_cons_of_mem a hc)
    simpa [Nat.succ_mul, Nat.add_comm] using Nat.add_le_add ha ht

private theorem mem_getLast?_flatten {chunks : List (List ℕ)} {a : ℕ}
    (h : [] ∉ chunks) (ha : a ∈ chunks.flatten.getLast?) :
    ∃ c ∈ chunks.getLast?, a ∈ c.getLast? := by
  have hn : chunks ≠ [] := by
    rintro rfl
    simp at ha
  have hc : chunks.getLast hn ≠ [] :=
    fun eq => h (eq ▸ getLast_mem hn)
  refine ⟨chunks.getLast hn, getLast_mem_getLast? hn, ?_⟩
  rw [← getLast_of_mem_getLast? ha, ← getLast_getLast_eq_getLast_flatten hn hc]
  exact getLast_mem_getLast? hc

private theorem mem_head?_flatten {chunks : List (List ℕ)} {a : ℕ}
    (h : [] ∉ chunks) (ha : a ∈ chunks.flatten.head?) :
    ∃ c ∈ chunks.head?, a ∈ c.head? := by
  have hn : chunks ≠ [] := by
    rintro rfl
    simp at ha
  have hc : chunks.head hn ≠ [] :=
    fun eq => h (eq ▸ head_mem hn)
  refine ⟨chunks.head hn, head_mem_head? hn, ?_⟩
  rw [← head_of_mem_head? ha, ← head_head_eq_head_flatten hn hc]
  exact head_mem_head? hc

/-- A nonempty position word has a maximal adjacent run at least as long as
the average run length. Both neighboring positions, when present, are
nonadjacent to the corresponding endpoint of the run. -/
theorem exists_long_maximal_run {word : List ℕ} (hw : word ≠ []) :
    ∃ before run after : List ℕ,
      word = before ++ (run ++ after) ∧
      run ≠ [] ∧ run.IsChain RunAdjacent ∧
      word.length ≤ (breakCount word + 1) * run.length ∧
      (∀ a ∈ before.getLast?, ∀ b ∈ run.head?, ¬ RunAdjacent a b) ∧
      (∀ a ∈ run.getLast?, ∀ b ∈ after.head?, ¬ RunAdjacent a b) := by
  let chunks := word.splitBy runTest
  obtain ⟨run, hr, hrmax⟩ := exists_longest_chunk (List.splitBy_ne_nil.mpr hw)
  change run ∈ chunks at hr
  have hnil : [] ∉ chunks := nil_notMem_splitBy runTest word
  have hnonempty : run ≠ [] := fun eq => hnil (eq ▸ hr)
  have hchain : run.IsChain RunAdjacent :=
    (isChain_of_mem_splitBy hr).imp fun _ _ hab => of_decide_eq_true hab
  have hlength : word.length ≤ (breakCount word + 1) * run.length := by
    have h := length_flatten_le chunks run.length hrmax
    simpa only [chunks, flatten_splitBy, splitBy_length hw] using h
  obtain ⟨pre, post, hsplit⟩ := mem_iff_append.mp hr
  have hsep := isChain_getLast_head_splitBy runTest word
  change chunks.IsChain _ at hsep
  rw [hsplit] at hsep
  have hpre : [] ∉ pre := fun h => hnil (hsplit ▸ mem_append_left _ h)
  have hpost : [] ∉ post :=
    fun h => hnil (hsplit ▸ mem_append_right _ (mem_cons_of_mem _ h))
  refine ⟨pre.flatten, run, post.flatten, ?_, hnonempty, hchain, hlength, ?_, ?_⟩
  · rw [← flatten_splitBy runTest word]
    change chunks.flatten = _
    simp [hsplit]
  · intro a ha b hb
    obtain ⟨c, hc, hac⟩ := mem_getLast?_flatten hpre ha
    obtain ⟨hc', hr', h⟩ :=
      (isChain_append.mp hsep).2.2 c hc run (by simp)
    rw [getLast_of_mem_getLast? hac, head_of_mem_head? hb] at h
    exact of_decide_eq_false h
  · intro a ha b hb
    obtain ⟨c, hc, hbc⟩ := mem_head?_flatten hpost hb
    obtain ⟨hr', hc', h⟩ := ((isChain_append.mp hsep).2.1).rel_head? hc
    rw [getLast_of_mem_getLast? ha, head_of_mem_head? hbc] at h
    exact of_decide_eq_false h

/-- A repetition-free adjacent run has a single direction. -/
theorem adjacent_chain_direction {word : List ℕ} (hn : word.Nodup)
    (hc : word.IsChain RunAdjacent) :
    word.IsChain (fun a b => a + 1 = b) ∨ word.IsChain (fun a b => b + 1 = a) := by
  induction word with
  | nil => exact Or.inl .nil
  | cons a tail ih =>
    cases tail with
    | nil => exact Or.inl (.singleton _)
    | cons b rest =>
      obtain ⟨hab, ht⟩ := isChain_cons_cons.mp hc
      cases rest with
      | nil =>
        exact hab.elim (fun h => Or.inl (.cons_cons h (.singleton _)))
          (fun h => Or.inr (.cons_cons h (.singleton _)))
      | cons c tail =>
        have hac : a ≠ c := fun eq => (nodup_cons.mp hn).1 (by simp [eq])
        rcases ih (nodup_cons.mp hn).2 ht with hup | hdown
        · have hbc := (isChain_cons_cons.mp hup).1
          apply Or.inl
          exact .cons_cons (by unfold RunAdjacent at hab; omega) hup
        · have hbc := (isChain_cons_cons.mp hdown).1
          apply Or.inr
          exact .cons_cons (by unfold RunAdjacent at hab; omega) hdown

theorem isChain_of_breakCount_eq_zero {word : List ℕ} (h : breakCount word = 0) :
    word.IsChain RunAdjacent := by
  induction word using List.twoStepInduction with
  | nil => exact .nil
  | singleton a => exact .singleton a
  | cons_cons a b rest _ ih =>
    by_cases hab : RunAdjacent a b
    · exact .cons_cons hab (ih b (by simpa [breakCount, hab] using h))
    · simp [breakCount, hab] at h

/-- A repetition-free word which is neither increasing nor decreasing has
at least one break. -/
theorem breakCount_pos_of_nonmonotone {word : List ℕ} (hn : word.Nodup)
    (hup : ¬ word.IsChain (· < ·)) (hdown : ¬ word.IsChain (· > ·)) :
    0 < breakCount word := by
  by_contra h
  have hz : breakCount word = 0 := by omega
  rcases adjacent_chain_direction hn (isChain_of_breakCount_eq_zero hz) with h | h
  · exact hup (h.imp fun _ _ he => by omega)
  · exact hdown (h.imp fun _ _ he => by omega)

#print axioms exists_long_maximal_run
#print axioms breakCount_pos_of_nonmonotone

end KiwiLean.Wave50_8
