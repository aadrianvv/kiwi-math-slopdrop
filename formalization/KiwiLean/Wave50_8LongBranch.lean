module

public import KiwiLean.Wave50_8Decode
public import KiwiLean.Wave50_8Runs
public import KiwiLean.Wave50_8Slide
public import Mathlib.Data.List.Basic

/-!
# Distinct slides through a long maximal run

A position immediately outside a maximal adjacent run can move past all but
the far endpoint of that run. This yields one variant per entry of the run.
For a terminal run, reverse the word to use the same construction. The decoder
uses last occurrences for leftward slides and first occurrences for rightward
slides.
-/

@[expose] public section

namespace KiwiLean.Wave50_8

open List Wave50_8Decode

private theorem breakCount_eq_zero_of_isChain {word : List ℕ}
    (h : word.IsChain RunAdjacent) : breakCount word = 0 := by
  induction word using List.twoStepInduction with
  | nil => rfl
  | singleton a => rfl
  | cons_cons a b rest _ ih =>
    obtain ⟨hab, htail⟩ := List.isChain_cons_cons.mp h
    simp [breakCount, hab, ih b htail]

private theorem left_run_slides {R : ℕ → ℕ → Prop}
    (hR : ∀ x y, ¬ RunAdjacent x y → R x y) {α : Type*} [DecidableEq α]
    (key : ℕ → α) {d : ℕ} {labels : List α} {before run after : List ℕ} {x : ℕ}
    (hd : 2 ≤ d) (hlabels : labels.Nodup)
    (hproj : (before ++ (run ++ x :: after)).map key = blockWord d labels)
    (hn : (before ++ (run ++ x :: after)).Nodup)
    (hw : (before ++ (run ++ x :: after)).Pairwise R)
    (hchain : run.IsChain RunAdjacent)
    (hend : ∀ z, run.getLast? = some z → ¬ RunAdjacent x z) :
    ∃ f : Fin run.length → List ℕ, Function.Injective f ∧
      ∀ k, (f k).Perm (before ++ (run ++ x :: after)) ∧ (f k).Pairwise R ∧
        lastOrder ((f k).map key) = labels := by
  have hp : x ∉ before := fun hm =>
    (List.nodup_append.mp hn).2.2 x hm x (List.mem_append_right _ List.mem_cons_self) rfl
  have hr := List.nodup_append.mp (List.nodup_append.mp hn).2.1
  have hx : x ∉ run := fun hm => hr.2.2 x hm x List.mem_cons_self rfl
  refine ⟨fun k => slideLeft before run after x (k.val + 1),
    slide_through_run_injective before run after x hp hx, fun k => ⟨?_, ?_, ?_⟩⟩
  · exact slideLeft_perm before run after x (k.val + 1)
  · exact pairwise_slide_through_run hw hchain hr.1 hx hend (hR x) (Nat.succ_pos _)
  · have he : ((before ++ run.take (k.val + 1)) ++ run.drop (k.val + 1)) ++ (x :: after) =
        before ++ (run ++ x :: after) := by
      rw [List.append_assoc before, List.take_append_drop, List.append_assoc]
    have hsplit : blockWord d labels =
        ((before.map key ++ (run.take (k.val + 1)).map key) ++
          (run.drop (k.val + 1)).map key) ++ (key x :: after.map key) := by
      simpa only [List.map_append, List.map_cons] using
        hproj.symm.trans (congrArg (List.map key) he.symm)
    simpa only [slideLeft, List.map_append, List.map_cons] using
      leftSlide_lastOrder hd hlabels hsplit

/-- For a word with a break, a maximal adjacent run of guaranteed length
supplies that many different legal words. Each still decodes to the original
block labels in at least one of the two occurrence orders. -/
theorem exists_long_run_variants {R : ℕ → ℕ → Prop}
    (hR : ∀ x y, ¬ RunAdjacent x y → R x y) {α : Type*} [DecidableEq α]
    (key : ℕ → α) {d : ℕ} {labels : List α} {word : List ℕ}
    (hd : 2 ≤ d) (hlabels : labels.Nodup)
    (hproj : word.map key = blockWord d labels)
    (hn : word.Nodup) (hw : word.Pairwise R) (hb : 0 < breakCount word) :
    ∃ L : ℕ, 0 < L ∧ word.length ≤ (breakCount word + 1) * L ∧
      ∃ f : Fin L → List ℕ, Function.Injective f ∧
        ∀ k, (f k).Perm word ∧ (f k).Pairwise R ∧
          (firstOrder ((f k).map key) = labels ∨ lastOrder ((f k).map key) = labels) := by
  have hwne : word ≠ [] := by rintro rfl; simp [breakCount] at hb
  obtain ⟨before, run, after, hword, hne, hc, hlen, hbefore, hafter⟩ :=
    exists_long_maximal_run hwne
  refine ⟨run.length, Nat.pos_of_ne_zero (fun heq => hne (List.length_eq_zero_iff.mp heq)), hlen, ?_⟩
  cases after with
  | cons x after =>
    rw [hword] at hproj hn hw
    have hend (z : ℕ) (hz : run.getLast? = some z) : ¬ RunAdjacent x z := by
      intro h
      exact hafter z (by simp [hz]) x (by simp) (h.elim Or.inr Or.inl)
    obtain ⟨f, hi, hf⟩ := left_run_slides hR key hd hlabels hproj hn hw hc hend
    refine ⟨f, hi, fun k => ?_⟩
    obtain ⟨hp, hpair, hlast⟩ := hf k
    exact ⟨by simpa only [hword] using hp, hpair, Or.inr hlast⟩
  | nil =>
    have hbefore_ne : before ≠ [] := by
      intro eq
      have he : word = run := by simpa [eq] using hword
      rw [he, breakCount_eq_zero_of_isChain hc] at hb
      omega
    obtain ⟨pre, x, hpre⟩ := (List.eq_nil_or_concat' before).resolve_left hbefore_ne
    have hreverse : word.reverse = [] ++ (run.reverse ++ x :: pre.reverse) := by
      simpa [hpre, List.reverse_append, List.append_assoc] using congrArg List.reverse hword
    have hproj_r : word.reverse.map key = blockWord d labels.reverse := by
      rw [List.map_reverse, hproj, blockWord_reverse]
    have hn_r : word.reverse.Nodup := List.nodup_reverse.mpr hn
    have hw_r : word.reverse.Pairwise (fun x y => R y x) := List.pairwise_reverse.mpr hw
    have hc_r : run.reverse.IsChain RunAdjacent :=
      List.isChain_reverse.mpr <| hc.imp fun _ _ h => h.elim Or.inr Or.inl
    have hR_r (a b : ℕ) (hab : ¬ RunAdjacent a b) : R b a :=
      hR b a fun h => hab (h.elim Or.inr Or.inl)
    have hend_r (z : ℕ) (hz : run.reverse.getLast? = some z) : ¬ RunAdjacent x z := by
      exact hbefore x (by simp [hpre]) z (by simpa using hz)
    rw [hreverse] at hproj_r hn_r hw_r
    obtain ⟨f, hi, hf⟩ := left_run_slides hR_r key hd (List.nodup_reverse.mpr hlabels)
      hproj_r hn_r hw_r hc_r hend_r
    have hfin : run.length = run.reverse.length := (List.length_reverse).symm
    refine ⟨fun k => (f (Fin.cast hfin k)).reverse, ?_, fun k => ?_⟩
    · intro a b hab
      apply Fin.ext
      exact congrArg (fun i : Fin run.reverse.length => i.val) (hi (List.reverse_inj.mp hab))
    · obtain ⟨hp, hpair, hlast⟩ := hf (Fin.cast hfin k)
      rw [← hreverse] at hp
      refine ⟨(List.reverse_perm _).trans (hp.trans (List.reverse_perm _)),
        List.pairwise_reverse.mpr hpair, Or.inl ?_⟩
      simpa [lastOrder] using congrArg List.reverse hlast

#print axioms exists_long_run_variants

end KiwiLean.Wave50_8
