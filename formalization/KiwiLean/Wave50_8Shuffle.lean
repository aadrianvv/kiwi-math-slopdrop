module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.List.OfFn
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Data.List.Basic

/-!
# Binary shuffles of two words

A subset of (a+b) slots of cardinality (a) describes how to merge two
ordered words. A Boolean predicate separating their letters recovers the
slot set and both restricted words.
-/

public section

namespace KiwiLean.Wave50_8Shuffle

open Finset

variable {α : Type*}

private def mergeBy : List Bool → List α → List α → List α
  | [], _, _ => []
  | true :: bits, x :: l, r => x :: mergeBy bits l r
  | false :: bits, l, y :: r => y :: mergeBy bits l r
  | _, _, _ => []

private theorem mergeBy_perm {bits : List Bool} {l r : List α}
    (hl : l.length = bits.count true) (hr : r.length = bits.count false) :
    (mergeBy bits l r).Perm (l ++ r) := by
  induction bits generalizing l r with
  | nil =>
    obtain rfl : l = [] := by simpa using hl
    obtain rfl : r = [] := by simpa using hr
    exact List.Perm.nil
  | cons flag bits ih =>
    cases flag with
    | false =>
      cases r with
      | nil => simp at hr
      | cons y r =>
        have hp := ih (l := l) (r := r) (by simpa using hl) (by simpa using hr)
        exact (hp.cons y).trans List.perm_middle.symm
    | true =>
      cases l with
      | nil => simp at hl
      | cons x l =>
        have hp := ih (l := l) (r := r) (by simpa using hl) (by simpa using hr)
        exact hp.cons x

private theorem mergeBy_pairwise {R : α → α → Prop} {bits : List Bool} {l r : List α}
    (hl : l.length = bits.count true) (hr : r.length = bits.count false)
    (hleft : l.Pairwise R) (hright : r.Pairwise R)
    (hcross : ∀ x ∈ l, ∀ y ∈ r, R x y ∧ R y x) :
    (mergeBy bits l r).Pairwise R := by
  induction bits generalizing l r with
  | nil => exact List.Pairwise.nil
  | cons flag bits ih =>
    cases flag with
    | false =>
      cases r with
      | nil => simp at hr
      | cons y r =>
        have hl' : l.length = bits.count true := by simpa using hl
        have hr' : r.length = bits.count false := by simpa using hr
        obtain ⟨hy, hry⟩ := List.pairwise_cons.mp hright
        apply List.pairwise_cons.mpr
        refine ⟨fun z hz => ?_, ih hl' hr' hleft hry
          (fun x hx z hz => hcross x hx z (List.mem_cons_of_mem y hz))⟩
        rcases List.mem_append.mp ((mergeBy_perm hl' hr').mem_iff.mp hz) with hz | hz
        · exact (hcross z hz y List.mem_cons_self).2
        · exact hy z hz
    | true =>
      cases l with
      | nil => simp at hl
      | cons x l =>
        have hl' : l.length = bits.count true := by simpa using hl
        have hr' : r.length = bits.count false := by simpa using hr
        obtain ⟨hx, hlx⟩ := List.pairwise_cons.mp hleft
        apply List.pairwise_cons.mpr
        refine ⟨fun z hz => ?_, ih hl' hr' hlx hright
          (fun y hy z hz => hcross y (List.mem_cons_of_mem x hy) z hz)⟩
        rcases List.mem_append.mp ((mergeBy_perm hl' hr').mem_iff.mp hz) with hz | hz
        · exact hx z hz
        · exact (hcross x List.mem_cons_self z hz).1

private theorem mergeBy_decode (p : α → Bool) {bits : List Bool} {l r : List α}
    (hl : l.length = bits.count true) (hr : r.length = bits.count false)
    (hpl : ∀ x ∈ l, p x = true) (hpr : ∀ x ∈ r, p x = false) :
    (mergeBy bits l r).filter p = l ∧
      (mergeBy bits l r).filter (fun x => !p x) = r ∧ (mergeBy bits l r).map p = bits := by
  induction bits generalizing l r with
  | nil =>
    obtain rfl : l = [] := by simpa using hl
    obtain rfl : r = [] := by simpa using hr
    exact ⟨rfl, rfl, rfl⟩
  | cons flag bits ih =>
    cases flag with
    | false =>
      cases r with
      | nil => simp at hr
      | cons y r =>
        obtain ⟨hleft, hright, hbits⟩ := ih (l := l) (r := r)
          (by simpa using hl) (by simpa using hr) hpl
          (fun z hz => hpr z (List.mem_cons_of_mem y hz))
        simp [mergeBy, hpr y List.mem_cons_self, hleft, hright, hbits]
    | true =>
      cases l with
      | nil => simp at hl
      | cons x l =>
        obtain ⟨hleft, hright, hbits⟩ := ih (l := l) (r := r)
          (by simpa using hl) (by simpa using hr)
          (fun z hz => hpl z (List.mem_cons_of_mem x hz)) hpr
        simp [mergeBy, hpl x List.mem_cons_self, hleft, hright, hbits]

private theorem mergeBy_map_filter (p : α → Bool) (w : List α) :
    mergeBy (w.map p) (w.filter p) (w.filter fun x => !p x) = w := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    cases hp : p x <;> simp [mergeBy, hp, ih]

private theorem countP_ofFn {n : ℕ} {β : Type*} (f : Fin n → β) (p : β → Bool) :
    (List.ofFn f).countP p = (univ.filter fun i => p (f i) = true).card := by
  rw [List.ofFn_eq_map, List.countP_map, List.countP_eq_length_filter]
  have hu : (List.finRange n).toFinset = univ := by simp
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _),
    List.toFinset_filter, hu]
  rfl

private def schedule {n : ℕ} (s : Finset (Fin n)) : List Bool :=
  List.ofFn fun i => decide (i ∈ s)

private theorem schedule_count_true {n : ℕ} (s : Finset (Fin n)) :
    (schedule s).count true = s.card := by
  rw [schedule, List.count_eq_countP, countP_ofFn]
  simp [Finset.filter_mem_eq_of_subset]

private theorem schedule_count_false {n : ℕ} (s : Finset (Fin n)) :
    (schedule s).count false = n - s.card := by
  rw [schedule, List.count_eq_countP, countP_ofFn]
  simp [Finset.filter_notMem_eq_sdiff, Finset.card_sdiff_of_subset]

/-- Read the left word at slots in `s` and the right word at remaining slots.
The length and cardinality premises on the theorems ensure no word is exhausted early. -/
def merge {a b : ℕ} (s : Finset (Fin (a + b))) (l r : List α) : List α :=
  mergeBy (schedule s) l r

/-- A shuffle is a permutation of the concatenated words. -/
theorem merge_perm {a b : ℕ} {s : Finset (Fin (a + b))} {l r : List α}
    (hs : s.card = a) (hl : l.length = a) (hr : r.length = b) :
    (merge s l r).Perm (l ++ r) := by
  exact mergeBy_perm (hl.trans ((schedule_count_true s).trans hs).symm)
    (by rwa [schedule_count_false, hs, Nat.add_sub_cancel_left])

/-- A shuffle preserves within-word constraints and any universally compatible cross pairs. -/
theorem merge_pairwise {a b : ℕ} {s : Finset (Fin (a + b))} {l r : List α}
    (hs : s.card = a) (hl : l.length = a) (hr : r.length = b)
    {R : α → α → Prop} (hleft : l.Pairwise R) (hright : r.Pairwise R)
    (hcross : ∀ x ∈ l, ∀ y ∈ r, R x y ∧ R y x) :
    (merge s l r).Pairwise R := by
  exact mergeBy_pairwise (hl.trans ((schedule_count_true s).trans hs).symm)
    (by rwa [schedule_count_false, hs, Nat.add_sub_cancel_left]) hleft hright hcross

private theorem merge_decode (p : α → Bool)
    {a b : ℕ} {s : Finset (Fin (a + b))} {l r : List α}
    (hs : s.card = a) (hl : l.length = a) (hr : r.length = b)
    (hpl : ∀ x ∈ l, p x = true) (hpr : ∀ x ∈ r, p x = false) :
    (merge s l r).filter p = l ∧
      (merge s l r).filter (fun x => !p x) = r ∧ (merge s l r).map p = schedule s := by
  exact mergeBy_decode p (hl.trans ((schedule_count_true s).trans hs).symm)
    (by rwa [schedule_count_false, hs, Nat.add_sub_cancel_left]) hpl hpr

/-- When a predicate separates the two sides, the output uniquely determines
both inputs and all left slots. -/
theorem merge_inj (p : α → Bool)
    {a b : ℕ} {s t : Finset (Fin (a + b))} {l r l' r' : List α}
    (hs : s.card = a) (ht : t.card = a)
    (hl : l.length = a) (hr : r.length = b) (hl' : l'.length = a) (hr' : r'.length = b)
    (hpl : ∀ x ∈ l, p x = true) (hpr : ∀ x ∈ r, p x = false)
    (hpl' : ∀ x ∈ l', p x = true) (hpr' : ∀ x ∈ r', p x = false)
    (he : merge s l r = merge t l' r') :
    s = t ∧ l = l' ∧ r = r' := by
  obtain ⟨hleft, hright, hslots⟩ := merge_decode p hs hl hr hpl hpr
  obtain ⟨hleft', hright', hslots'⟩ := merge_decode p ht hl' hr' hpl' hpr'
  rw [he] at hleft hright hslots
  refine ⟨?_, hleft.symm.trans hleft', hright.symm.trans hright'⟩
  ext i
  have hi := congrFun (List.ofFn_injective (hslots.symm.trans hslots')) i
  exact decide_eq_decide.mp hi

/-- The slots of a word whose letters satisfy a Boolean predicate. -/
@[expose] def positions (p : α → Bool) (w : List α) {n : ℕ} (h : w.length = n) : Finset (Fin n) :=
  univ.filter fun i => p (w.get (Fin.cast h.symm i)) = true

theorem positions_card (p : α → Bool) (w : List α) {n : ℕ} (h : w.length = n) :
    (positions p w h).card = (w.filter p).length := by
  subst n
  unfold positions
  rw [← countP_ofFn, List.countP_eq_length_filter]
  simp

/-- Every word is reconstructed by merging its two restrictions at their original slots. -/
theorem merge_positions (p : α → Bool) (w : List α) {a b : ℕ} (h : w.length = a + b) :
    merge (positions p w h) (w.filter p) (w.filter fun x => !p x) = w := by
  have hs : schedule (positions p w h) = w.map p := by
    generalize he : a + b = n at h ⊢
    clear he a b
    subst n
    simp [schedule, positions]
  rw [merge, hs, mergeBy_map_filter]

/-- There are exactly `(a+b).choose a` left-slot sets. -/
theorem card_schedules (a b : ℕ) :
    (univ.powersetCard a : Finset (Finset (Fin (a + b)))).card = (a + b).choose a := by
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- A shuffle is equivalent to its slot set and its two ordered restrictions.
Each family consists of words of the prescribed length and side of the predicate. -/
noncomputable def shufflesEquiv (p : α → Bool) {a b : ℕ}
    (left right : List α → Prop)
    (hleft : ∀ l, left l → l.length = a ∧ ∀ x ∈ l, p x = true)
    (hright : ∀ r, right r → r.length = b ∧ ∀ x ∈ r, p x = false) :
    ({s : Finset (Fin (a + b)) // s.card = a} × {l : List α // left l} ×
      {r : List α // right r}) ≃
      {w : List α // left (w.filter p) ∧ right (w.filter fun x => !p x)} := by
  let combine (v : {s : Finset (Fin (a + b)) // s.card = a} ×
      {l : List α // left l} × {r : List α // right r}) :
      {w : List α // left (w.filter p) ∧ right (w.filter fun x => !p x)} :=
    ⟨merge v.1.val v.2.1.val v.2.2.val, by
      have hl := hleft _ v.2.1.property
      have hr := hright _ v.2.2.property
      obtain ⟨hwl, hwr, _⟩ := merge_decode p v.1.property hl.1 hr.1 hl.2 hr.2
      exact ⟨hwl.symm ▸ v.2.1.property, hwr.symm ▸ v.2.2.property⟩⟩
  refine Equiv.ofBijective combine ⟨?_, ?_⟩
  · intro v v' heq
    have hl := hleft _ v.2.1.property
    have hr := hright _ v.2.2.property
    have hl' := hleft _ v'.2.1.property
    have hr' := hright _ v'.2.2.property
    obtain ⟨hs, hlr, hrr⟩ := merge_inj p v.1.property v'.1.property hl.1 hr.1 hl'.1 hr'.1
      hl.2 hr.2 hl'.2 hr'.2 (congrArg Subtype.val heq)
    exact Prod.ext (Subtype.ext hs) (Prod.ext (Subtype.ext hlr) (Subtype.ext hrr))
  · rintro ⟨w, hwleft, hwright⟩
    have hl := hleft _ hwleft
    have hr := hright _ hwright
    have hlen : w.length = a + b := (List.length_eq_length_filter_add p).trans
      (congrArg₂ (· + ·) hl.1 hr.1)
    have hs := (positions_card p w hlen).trans hl.1
    exact ⟨⟨⟨positions p w hlen, hs⟩, ⟨w.filter p, hwleft⟩,
      ⟨w.filter (fun x => !p x), hwright⟩⟩, Subtype.ext (merge_positions p w hlen)⟩

/-- The number of words with prescribed left and right restriction families. -/
theorem card_shuffles (p : α → Bool) {a b : ℕ}
    (left right : List α → Prop)
    (hleft : ∀ l, left l → l.length = a ∧ ∀ x ∈ l, p x = true)
    (hright : ∀ r, right r → r.length = b ∧ ∀ x ∈ r, p x = false) :
    Nat.card {w : List α // left (w.filter p) ∧ right (w.filter fun x => !p x)} =
      (a + b).choose a * Nat.card {l : List α // left l} * Nat.card {r : List α // right r} := by
  rw [Nat.card_congr (shufflesEquiv p left right hleft hright).symm,
    Nat.card_prod, Nat.card_prod, Nat.card_eq_fintype_card,
    Fintype.card_finset_len, Fintype.card_fin, Nat.mul_assoc]

#print axioms merge_perm
#print axioms merge_pairwise
#print axioms merge_inj
#print axioms merge_positions
#print axioms card_schedules
#print axioms card_shuffles

end KiwiLean.Wave50_8Shuffle
