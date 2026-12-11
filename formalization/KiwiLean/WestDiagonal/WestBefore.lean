import KiwiLean.WestDiagonal.WestCutoffRanks

namespace KiwiLean.Wave56_7

theorem before_cons_ne_left {x a b : Nat} {w : List Nat} (h : x ≠ a) :
    BeforeKey (x::w) a b ↔ BeforeKey w a b := by
  constructor
  · rintro ⟨A,B,hW,hb⟩
    cases A with
    | nil => exact (h (List.cons.inj hW).1).elim
    | cons y A => exact ⟨A,B,(List.cons.inj hW).2,hb⟩
  · rintro ⟨A,B,hW,hb⟩
    exact ⟨x::A,B,congrArg (x::·) hW,hb⟩

theorem before_cons_same_left {a b : Nat} {w : List Nat} (h : a ∉ w) :
    BeforeKey (a::w) a b ↔ b ∈ w := by
  constructor
  · rintro ⟨A,B,hW,hb⟩
    cases A with
    | nil => simpa [(List.cons.inj hW).2] using hb
    | cons y A =>
      have K := (List.cons.inj hW).2
      exact (h (by rw [K]; simp)).elim
  · intro hb
    exact ⟨[],w,rfl,hb⟩

theorem before_false_of_absent {w : List Nat} {a b : Nat} (h : b ∉ w) :
    ¬ BeforeKey w a b := by
  rintro ⟨A,B,rfl,hb⟩
  exact h (List.mem_append_right _ (List.mem_cons_of_mem _ hb))

theorem beforeKey_iff_idxOf_lt {w : List Nat} {a b : Nat}
    (hN : w.Nodup) (ha : a ∈ w) (hb : b ∈ w) :
    BeforeKey w a b ↔ w.idxOf a < w.idxOf b := by
  induction w with
  | nil => simp at ha
  | cons x w ih =>
    obtain ⟨hNot,hN⟩ := List.nodup_cons.mp hN
    by_cases hxa : x=a
    · subst x
      rw [before_cons_same_left hNot,List.idxOf_cons_self]
      by_cases hab : a=b
      · subst b
        simp [hNot]
      · simp [List.idxOf_cons_ne w hab,(List.mem_cons.mp hb).resolve_left (Ne.symm hab)]
    · rw [before_cons_ne_left hxa,List.idxOf_cons_ne w hxa]
      by_cases hxb : x=b
      · subst x
        rw [List.idxOf_cons_self]
        simp [before_false_of_absent hNot]
      · rw [List.idxOf_cons_ne w hxb,Nat.succ_lt_succ_iff]
        exact ih hN ((List.mem_cons.mp ha).resolve_left (Ne.symm hxa))
          ((List.mem_cons.mp hb).resolve_left (Ne.symm hxb))

theorem beforeKey_filter {w : List Nat} {a b : Nat} (hN : w.Nodup)
    (f : Nat → Bool) (ha : f a = true) (hb : f b = true) :
    BeforeKey (w.filter f) a b ↔ BeforeKey w a b := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    obtain ⟨hNot,hN⟩ := List.nodup_cons.mp hN
    by_cases hxa : x=a
    · subst x
      simp only [List.filter_cons,ha,ite_true]
      rw [before_cons_same_left hNot,before_cons_same_left (fun h => hNot (List.mem_filter.mp h).1)]
      simp [hb]
    · rw [before_cons_ne_left hxa]
      by_cases hx : f x = true
      · simp only [List.filter_cons,hx,ite_true]
        rw [before_cons_ne_left hxa]
        exact ih hN
      · simp only [List.filter_cons,hx]
        exact ih hN

#print axioms beforeKey_filter
#print axioms beforeKey_iff_idxOf_lt
end KiwiLean.Wave56_7
