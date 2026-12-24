module

public import KiwiLean.P5a.Lis

/-!
# Greedy matching of an ordered word of fine bins

A demand word lists each requested label once per requested hit.  Before
time `t` the greedy count is the length of the longest prefix already
realizable as a subsequence.  The target stays at the last label after
completion, with no additional hits counted.
-/

@[expose] public section
namespace KiwiLean.P5a.FineBins

def count (x : ℕ → ℕ) (l : List ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => count x l t + if l[count x l t]? = some (x t) then 1 else 0

def target (x : ℕ → ℕ) (l : List ℕ) (t : ℕ) : ℕ :=
  (l[count x l t]?).getD (l.getLast?.getD 0)

@[simp] theorem count_zero (x : ℕ → ℕ) (l : List ℕ) : count x l 0 = 0 := rfl

theorem count_succ (x : ℕ → ℕ) (l : List ℕ) (t : ℕ) :
    count x l (t+1) = count x l t + if l[count x l t]? = some (x t) then 1 else 0 := rfl

variable {x y : ℕ → ℕ} {l : List ℕ} {t n m B : ℕ}

theorem count_mono (x : ℕ → ℕ) (l : List ℕ) : Monotone (count x l) :=
  monotone_nat_of_le_succ fun _ => Nat.le_add_right _ _

theorem count_le (x : ℕ → ℕ) (l : List ℕ) (t : ℕ) : count x l t ≤ l.length := by
  induction t with
  | zero => exact Nat.zero_le _
  | succ t ih =>
    rw [count_succ]
    split
    next h => exact (List.getElem?_eq_some_iff.mp h).choose
    next => exact ih

theorem count_prefix (h : ∀ r < t, x r = y r) (l : List ℕ) : count x l t = count y l t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [count_succ, count_succ, ih (fun r hr => h r (Nat.lt_succ_of_lt hr)), h t (by omega)]

theorem target_prefix (h : ∀ r < t, x r = y r) (l : List ℕ) : target x l t = target y l t := by
  rw [target, target, count_prefix h]

theorem hit_iff (x : ℕ → ℕ) (l : List ℕ) (t : ℕ) :
    l[count x l t]? = some (x t) ↔ count x l t < l.length ∧ target x l t = x t := by
  constructor
  · intro h
    exact ⟨(List.getElem?_eq_some_iff.mp h).choose, by simp [target, h]⟩
  · rintro ⟨h, he⟩
    exact List.getElem?_eq_some_iff.mpr ⟨h, by simpa [target, h] using he⟩

theorem count_real_eq_sum (x : ℕ → ℕ) (l : List ℕ) (n : ℕ) :
    (count x l n : ℝ) = ∑ t ∈ Finset.range n,
      if count x l t < l.length ∧ target x l t = x t then (1 : ℝ) else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [count_succ, Finset.sum_range_succ, Nat.cast_add, ih]
    simp [hit_iff]

private theorem target_eq (x : ℕ → ℕ) (h : 0 < l.length) (t : ℕ) :
    target x l t = l[min (count x l t) (l.length - 1)]'(by omega) := by
  rw [target, List.getLast?_eq_getElem?]
  by_cases ht : count x l t < l.length
  · simp [ht, min_eq_left (show count x l t ≤ l.length - 1 by omega)]
  · simp [List.getElem?_eq_none (le_of_not_gt ht), show l.length - 1 < l.length by omega,
      min_eq_right (show l.length - 1 ≤ count x l t by omega)]

theorem target_mono (x : ℕ → ℕ) (hl : l.Pairwise (· ≤ ·)) : Monotone (target x l) := by
  intro i j hij
  by_cases h : 0 < l.length
  · rw [target_eq x h, target_eq x h]
    exact hl.rel_get_of_le (a := ⟨min (count x l i) (l.length-1), by omega⟩)
      (b := ⟨min (count x l j) (l.length-1), by omega⟩)
      (min_le_min (count_mono x l hij) le_rfl)
  · have he := List.length_eq_zero_iff.mp (Nat.eq_zero_of_not_pos h)
    simp [target, he]

theorem target_lt (x : ℕ → ℕ) (hB : 0 < B) (hl : ∀ a ∈ l, a < B) (t : ℕ) :
    target x l t < B := by
  by_cases h : 0 < l.length
  · rw [target_eq x h]
    exact hl _ (List.getElem_mem _)
  · have he := List.length_eq_zero_iff.mp (Nat.eq_zero_of_not_pos h)
    simpa [target, he] using hB

theorem take_count_sublist (x : ℕ → ℕ) (l : List ℕ) (n : ℕ) :
    (l.take (count x l n)).Sublist ((List.range n).map x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [count_succ, List.range_succ, List.map_append, List.map_singleton]
    split
    next h =>
      rw [List.take_add_one, h]
      exact ih.append_right _
    next => exact ih.trans (List.sublist_append_left _ _)

/-- Greedy matching never falls behind a realizing subsequence. -/
theorem le_count_of_take_sublist (hm : m ≤ l.length)
    (hs : (l.take m).Sublist ((List.range n).map x)) : m ≤ count x l n := by
  induction n generalizing m with
  | zero =>
    have h := hs.length_le
    simpa [List.length_take, min_eq_left hm] using h
  | succ n ih =>
    cases m with
    | zero => exact Nat.zero_le _
    | succ m =>
      rw [List.take_succ_eq_append_getElem hm, List.range_succ, List.map_append,
        List.map_singleton] at hs
      have hr := hs.reverse
      simp only [List.reverse_append, List.reverse_singleton, List.singleton_append] at hr
      rcases List.sublist_cons_iff.mp hr with h | ⟨r, hr', h⟩
      · apply le_trans (ih hm _) (count_mono x l (Nat.le_succ _))
        rw [List.take_succ_eq_append_getElem hm]
        simpa using h.reverse
      · obtain ⟨he, rfl⟩ := List.cons.inj hr'
        have hle := ih (show m ≤ l.length by omega) (by simpa using h.reverse)
        rcases hle.eq_or_lt with heq | hlt
        · rw [count_succ, ← heq, List.getElem?_eq_getElem hm, he, ite_eq_left rfl]
        · exact hlt.trans_le (count_mono x l (Nat.le_succ _))

theorem count_eq_length_iff (x : ℕ → ℕ) (l : List ℕ) (n : ℕ) :
    count x l n = l.length ↔ l.Sublist ((List.range n).map x) := by
  constructor
  · intro h
    simpa [h] using take_count_sublist x l n
  · intro h
    exact (count_le x l n).antisymm
      (le_count_of_take_sublist le_rfl (by simpa using h))

section Measurability
variable {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℕ → ℕ}
    (hx : ∀ r < t, Measurable (fun ω => X ω r))
include hx

theorem measurable_count (l : List ℕ) : Measurable (fun ω => count (X ω) l t) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    have hm := ih (fun r hr => hx r (Nat.lt_succ_of_lt hr))
    exact (measurable_of_countable (fun z : ℕ × ℕ =>
      z.1 + if l[z.1]? = some z.2 then 1 else 0)).comp
      (hm.prodMk (hx t (Nat.lt_succ_self _)))

theorem measurable_target (l : List ℕ) : Measurable (fun ω => target (X ω) l t) :=
  (measurable_of_countable (fun i : ℕ => l[i]?.getD (l.getLast?.getD 0))).comp
    (measurable_count hx l)

end Measurability
end KiwiLean.P5a.FineBins
