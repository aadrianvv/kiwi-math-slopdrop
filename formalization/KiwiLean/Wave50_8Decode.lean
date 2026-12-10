module

public import Mathlib.Data.List.Nodup

/-!
# Decoding a run word after a single slide

A run word replaces each distinct block label with at least two consecutive copies.
After moving one entry to the right, the order of first occurrences recovers the
block labels. After moving one entry to the left, the order of last occurrences
does so. The position of the entry and its destination need not be recovered.
-/

@[expose] public section

namespace KiwiLean.Wave50_8Decode

variable {α : Type*}

/-- The word of block labels obtained by expanding each label to a run of length `d`. -/
def blockWord (d : ℕ) (labels : List α) : List α :=
  labels.flatMap (List.replicate d)

private theorem mem_blockWord {d : ℕ} {labels : List α} {x : α}
    (hd : d ≠ 0) : x ∈ blockWord d labels ↔ x ∈ labels := by
  simp only [blockWord, List.mem_flatMap, List.mem_replicate]
  exact ⟨fun ⟨_, hy, _, hxy⟩ => hxy ▸ hy, fun hx => ⟨x, hx, hd, rfl⟩⟩

theorem blockWord_reverse (d : ℕ) (labels : List α) :
    (blockWord d labels).reverse = blockWord d labels.reverse := by
  simp [blockWord, List.reverse_flatMap, Function.comp_def]

/-- A selected entry was either preceded by a copy or is immediately followed by one. -/
private theorem mem_prefix_or_next_copy {d : ℕ} (hd : 2 ≤ d)
    {labels before after : List α} {x : α}
    (h : blockWord d labels = before ++ x :: after) :
    x ∈ before ∨ ∃ tail, after = x :: tail := by
  induction labels generalizing before after with
  | nil => simp [blockWord] at h
  | cons y labels ih =>
    change List.replicate d y ++ blockWord d labels = before ++ x :: after at h
    rcases List.append_eq_append_iff.mp h with ⟨rest, rfl, heq⟩ |
      ⟨rest, hrep, heq⟩
    · rcases ih heq with hm | hnext
      · exact Or.inl (List.mem_append_right _ hm)
      · exact Or.inr hnext
    · cases rest with
      | nil =>
        have h' : blockWord d labels = [] ++ x :: after := by simpa using heq.symm
        rcases ih h' with hm | hnext
        · simp at hm
        · exact Or.inr hnext
      | cons z zs =>
        have hxz : x = z := (List.cons.inj heq).1
        subst z
        have hxy : x = y := (List.mem_replicate.mp
          (hrep.symm ▸ List.mem_append_right before List.mem_cons_self)).2
        cases before with
        | cons a before =>
          have hay : a = y := (List.mem_replicate.mp
            (hrep.symm ▸ List.mem_append_left (x :: zs) List.mem_cons_self)).2
          exact Or.inl (List.mem_cons.mpr (Or.inl (hxy.trans hay.symm)))
        | nil =>
          subst y
          obtain ⟨t, ht⟩ : ∃ t, d = t + 2 := ⟨d - 2, by omega⟩
          subst d
          have hz : List.replicate (t + 1) x = zs := by
            exact (List.cons.inj hrep).2
          have ha : after = zs ++ blockWord (t + 2) labels := (List.cons.inj heq).2
          exact Or.inr ⟨List.replicate t x ++ blockWord (t + 2) labels, by
            rw [ha, ← hz, List.replicate_succ, List.cons_append]⟩

variable [DecidableEq α]

/-- The distinct labels in order of their first occurrences. -/
def firstOrder (word : List α) : List α := word.eraseDups

/-- The distinct labels in order of their last occurrences. -/
def lastOrder (word : List α) : List α := (firstOrder word.reverse).reverse

private theorem firstOrder_delete_prior {before after : List α} {x : α}
    (hx : x ∈ before) :
    firstOrder (before ++ x :: after) = firstOrder (before ++ after) := by
  rw [firstOrder, firstOrder, List.eraseDups_append, List.eraseDups_append,
    List.cons_removeAll]
  simp [hx]

/-- First-occurrence decoding recovers the labels of an unslid run word. -/
theorem firstOrder_blockWord {d : ℕ} {labels : List α}
    (hd : d ≠ 0) (hn : labels.Nodup) :
    firstOrder (blockWord d labels) = labels := by
  induction labels with
  | nil => rfl
  | cons y labels ih =>
    rw [List.nodup_cons] at hn
    have hremove : (blockWord d labels).removeAll (List.replicate d y) = blockWord d labels := by
      apply List.filter_eq_self.mpr
      intro x hx
      have hxy : x ≠ y := fun h => hn.1 (h ▸ (mem_blockWord hd).mp hx)
      simp [List.mem_replicate, hxy]
    have hrep : (List.replicate d y).eraseDups = [y] := by
      cases d with
      | zero => exact (hd rfl).elim
      | succ d =>
        rw [List.replicate_succ, List.eraseDups_cons]
        simp
    change (List.replicate d y ++ blockWord d labels).eraseDups = y :: labels
    rw [List.eraseDups_append, hremove, hrep]
    change y :: firstOrder (blockWord d labels) = y :: labels
    rw [ih hn.2]

/-- A rightward slide preserves decoding by first occurrence. -/
theorem rightSlide_firstOrder {d : ℕ} {labels before middle after : List α} {x : α}
    (hd : 2 ≤ d) (hn : labels.Nodup)
    (h : blockWord d labels = before ++ (x :: (middle ++ after))) :
    firstOrder ((before ++ middle) ++ (x :: after)) = labels := by
  have hslide : firstOrder ((before ++ middle) ++ (x :: after)) =
      firstOrder (before ++ (x :: (middle ++ after))) := by
    have hor := mem_prefix_or_next_copy hd h
    rcases hor with hm | ⟨tail, htail⟩
    · rw [firstOrder_delete_prior (List.mem_append_left middle hm),
        firstOrder_delete_prior hm, List.append_assoc]
    · cases middle with
      | nil => simp
      | cons z middle =>
        have hzx : z = x := (List.cons.inj htail).1
        subst z
        have hleft : (before ++ (x :: middle)) ++ (x :: after) =
            ((before ++ [x]) ++ middle) ++ (x :: after) := by
          simp [List.append_assoc]
        have hright : before ++ (x :: ((x :: middle) ++ after)) =
            (before ++ [x]) ++ (x :: (middle ++ after)) := by
          simp [List.append_assoc]
        have hx : x ∈ before ++ [x] := List.mem_append_right before List.mem_cons_self
        rw [hleft, hright, firstOrder_delete_prior (List.mem_append_left middle hx),
          firstOrder_delete_prior hx, List.append_assoc]
  rw [hslide, ← h, firstOrder_blockWord (by omega) hn]

/-- A leftward slide preserves decoding by last occurrence. -/
theorem leftSlide_lastOrder {d : ℕ} {labels before middle after : List α} {x : α}
    (hd : 2 ≤ d) (hn : labels.Nodup)
    (h : blockWord d labels = (before ++ middle) ++ (x :: after)) :
    lastOrder (before ++ (x :: (middle ++ after))) = labels := by
  have hr : blockWord d labels.reverse =
      after.reverse ++ (x :: (middle.reverse ++ before.reverse)) := by
    simpa [blockWord_reverse, List.reverse_append, List.reverse_cons, List.append_assoc]
      using congrArg List.reverse h
  have hdecode := rightSlide_firstOrder hd (List.nodup_reverse.mpr hn) hr
  simpa [lastOrder, List.reverse_append, List.reverse_cons, List.append_assoc]
    using congrArg List.reverse hdecode

end KiwiLean.Wave50_8Decode

#print axioms KiwiLean.Wave50_8Decode.rightSlide_firstOrder
#print axioms KiwiLean.Wave50_8Decode.leftSlide_lastOrder
