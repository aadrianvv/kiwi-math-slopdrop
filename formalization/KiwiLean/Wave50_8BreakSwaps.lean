module

public import KiwiLean.Wave50_8Runs
public import KiwiLean.Wave50_8Decode

/-!
# Distinct single swaps at the breaks of an inverse word

Swapping the entries at one break preserves every comparison required by the
orientation of the path of positions.
-/

public section

namespace KiwiLean.Wave50_8

open List

private def breakSwaps : List ℕ → List (List ℕ)
  | a :: b :: rest =>
    (if RunAdjacent a b then [] else [b :: a :: rest]) ++
      (breakSwaps (b :: rest)).map (a :: ·)
  | _ => []

/-- The original word and the words obtained by swapping one break. -/
def breakVariants (word : List ℕ) : List (List ℕ) := word :: breakSwaps word

theorem length_breakVariants (word : List ℕ) :
    (breakVariants word).length = breakCount word + 1 := by
  have h : (breakSwaps word).length = breakCount word := by
    induction word using List.twoStepInduction with
    | nil => rfl
    | singleton a => rfl
    | cons_cons a b rest _ ih =>
      by_cases hab : RunAdjacent a b <;> simp [breakSwaps, breakCount, hab, ih b, Nat.add_comm]
  simp [breakVariants, h]

private theorem breakSwaps_eq_swap {word out : List ℕ} (hout : out ∈ breakSwaps word) :
    ∃ (before : List ℕ) (a b : ℕ) (after : List ℕ),
      word = before ++ a :: b :: after ∧
      out = before ++ b :: a :: after ∧ ¬ RunAdjacent a b := by
  induction word using List.twoStepInduction generalizing out with
  | nil => simp [breakSwaps] at hout
  | singleton a => simp [breakSwaps] at hout
  | cons_cons a b rest _ ih =>
    simp only [breakSwaps, mem_append, mem_map] at hout
    rcases hout with h | ⟨w, hw, rfl⟩
    · by_cases hab : RunAdjacent a b
      · simp [hab] at h
      · obtain rfl : out = b :: a :: rest := by simpa [hab] using h
        exact ⟨[], a, b, rest, rfl, rfl, hab⟩
    · obtain ⟨p, x, y, s, heq, hswap, hna⟩ := ih b hw
      exact ⟨a :: p, x, y, s, by simp [heq], by simp [hswap], hna⟩

/-- Every single break swap leaves both the prefix and the suffix fixed. -/
theorem breakVariants_eq_or_swap {word out : List ℕ} (hout : out ∈ breakVariants word) :
    out = word ∨ ∃ (before : List ℕ) (a b : ℕ) (after : List ℕ),
      word = before ++ a :: b :: after ∧
      out = before ++ b :: a :: after ∧ ¬ RunAdjacent a b :=
  (mem_cons.mp hout).imp_right breakSwaps_eq_swap

/-- Single swaps at different breaks give different outputs for a repetition-free word. -/
theorem nodup_breakVariants {word : List ℕ} (hn : word.Nodup) :
    (breakVariants word).Nodup := by
  induction word using List.twoStepInduction with
  | nil => simp [breakVariants, breakSwaps]
  | singleton a => simp [breakVariants, breakSwaps]
  | cons_cons a b rest _ ih =>
    obtain ⟨horiginal, htail⟩ := nodup_cons.mp (ih b hn.of_cons)
    have hab : a ≠ b := fun heq =>
      (nodup_cons.mp hn).1 (heq ▸ mem_cons_self)
    let mapped := (breakSwaps (b :: rest)).map (a :: ·)
    have hmap : mapped.Nodup :=
      htail.map fun _ _ h => (List.cons.inj h).2
    have ha : a :: b :: rest ∉ mapped := by
      intro h
      obtain ⟨w, hm, he⟩ := mem_map.mp h
      exact horiginal ((List.cons.inj he).2 ▸ hm)
    have hb : b :: a :: rest ∉ mapped := by
      intro h
      obtain ⟨w, _, he⟩ := mem_map.mp h
      exact hab (List.cons.inj he).1
    by_cases hadj : RunAdjacent a b
    · simp only [breakVariants, breakSwaps, ite_eq_left hadj, nil_append]
      exact nodup_cons.mpr ⟨ha, hmap⟩
    · simp only [breakVariants, breakSwaps, ite_eq_right hadj, singleton_append]
      have hne : a :: b :: rest ≠ b :: a :: rest := fun he => hab (List.cons.inj he).1
      exact nodup_cons.mpr ⟨(fun h => (mem_cons.mp h).elim hne ha), nodup_cons.mpr ⟨hb, hmap⟩⟩

/-- Every break variant consists of the same positions, and still respects
the comparisons on the path. -/
theorem breakVariants_sound {R : ℕ → ℕ → Prop} {word out : List ℕ}
    (hR : ∀ x y, ¬ RunAdjacent x y → R y x)
    (hw : word.Pairwise R) (hout : out ∈ breakVariants word) :
    out.Perm word ∧ out.Pairwise R := by
  rcases breakVariants_eq_or_swap hout with rfl | ⟨p, a, b, s, rfl, rfl, h⟩
  · exact ⟨List.Perm.refl _, hw⟩
  have hperm : (b :: a :: s).Perm (a :: b :: s) := List.Perm.swap a b s
  refine ⟨hperm.append_left p, ?_⟩
  obtain ⟨hp, habs, hpabs⟩ := pairwise_append.mp hw
  obtain ⟨ha, hbs⟩ := pairwise_cons.mp habs
  obtain ⟨hb, hs⟩ := pairwise_cons.mp hbs
  apply pairwise_append.mpr
  refine ⟨hp, pairwise_cons.mpr ⟨?_, pairwise_cons.mpr ⟨?_, hs⟩⟩, ?_⟩
  · intro x hx
    rcases mem_cons.mp hx with rfl | hx
    · exact hR _ _ h
    · exact hb x hx
  · exact fun x hx => ha x (mem_cons_of_mem b hx)
  · exact fun x hx y hy => hpabs x hx y (hperm.mem_iff.mp hy)

open KiwiLean.Wave50_8Decode in
/-- Projecting a single swap to the keys of inflated blocks preserves decoding
by first occurrence, because the swap is a rightward slide of one entry. -/
theorem breakVariants_firstOrder {α : Type*} [DecidableEq α] (key : ℕ → α)
    {d : ℕ} {labels : List α} {word out : List ℕ} (hd : 2 ≤ d) (hn : labels.Nodup)
    (hw : word.map key = blockWord d labels) (hout : out ∈ breakVariants word) :
    firstOrder (out.map key) = labels := by
  rcases breakVariants_eq_or_swap hout with rfl | ⟨p, a, b, s, rfl, rfl, _⟩
  · rw [hw]
    exact firstOrder_blockWord (by omega) hn
  · have hs : blockWord d labels = p.map key ++ (key a :: ([key b] ++ s.map key)) := by
      simpa using hw.symm
    simpa [List.append_assoc] using rightSlide_firstOrder hd hn hs

#print axioms length_breakVariants
#print axioms nodup_breakVariants
#print axioms breakVariants_sound
#print axioms breakVariants_firstOrder

end KiwiLean.Wave50_8
