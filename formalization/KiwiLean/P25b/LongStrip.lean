import KiwiLean.P25b.StretchBound

/-! R408 §6. Transfer the uniform length bound for each initial
stretch to every suffix of every actual path history. A level-k
gate spends at most two extra occurrences before it resets. -/

namespace KiwiLean.P25b.Surgery.Picture
open Normalize Finset Event
set_option autoImplicit false

universe u
variable {α : Type u} [DecidableEq α] {P : Base α} {Q : Finset (Products P)}
    {N : ℕ} {t : Picture Q N} {k T : ℕ} {ops : Finset (Branch (Colours P))}

private theorem stopped_cons {w : List Event} {x : Event} (s : Stopped k T w)
    (h : streak k (x::w) ≤ T) : Stopped k T (x::w) := by
  intro u hu
  rcases List.suffix_cons_iff.mp hu with rfl|sub
  · exact h
  exact s u sub

private theorem spend {w : List Event} {a s : ℕ}
    (room : streak k w + (if a < k then 0 else s + if a = k then 1 else 0) ≤ T)
    (small : s ≤ T) : streak k (node a :: w) + s ≤ T := by
  rw [streak]
  split <;> split_ifs at room ⊢ <;> omega

private theorem suffix_bound (hk : k < N) (v : Live ops t)
    (gt : AllNodes (GateLE k) t) (tr : AllNodes (fun x => ¬ Eligible k x) t)
    (rd : AllNodes (fun x => ¬ Reducible x) t) {b : Bool} {w : List Event}
    (size : T = 3 * threshold Q N + 5)
    (prev : Stopped k T (if b then reset t.top.level :: w else w))
    (room : streak k (if b then reset t.top.level :: w else w) + stretch k t ≤ T) :
    Every (Stopped k T) t b w := by
  induction v generalizing b w with
  | @tip a c z =>
    rw [stretch] at room
    apply stopped_cons prev
    rw [streak]
    split_ifs at room ⊢ <;> omega
  | @pass a L t empty step v ih =>
    rw [stretch] at room
    have pay := spend room (size.symm ▸ stretch_le hk v tr.2 rd.2)
    have ok := stopped_cons prev ((Nat.le_add_right ..).trans pay)
    exact ⟨ok,ih gt.2 tr.2 rd.2 ok pay⟩
  | @fork a o x y mem left right vx vy ix iy =>
    rw [stretch] at room
    have sx : stretch k x ≤ T := size.symm ▸ stretch_le hk vx tr.2.1 rd.2.1
    have sy : stretch k y ≤ T := size.symm ▸ stretch_le hk vy tr.2.2 rd.2.2
    have pay := spend room (max_le sx sy)
    have ok := stopped_cons prev ((Nat.le_add_right ..).trans pay)
    exact ⟨ok,ix gt.2.1 tr.2.1 rd.2.1 ok ((Nat.add_le_add_left (le_max_left ..) _).trans pay),
      iy gt.2.2 tr.2.2 rd.2.2 ok ((Nat.add_le_add_left (le_max_right ..) _).trans pay)⟩
  | @gate a L t empty same step v ih =>
    subst a
    rw [stretch,top] at room
    have low : t.top.level.val ≤ k := gt.1
    let x := visit t.top.level b w
    let y := visit t.top.level false x
    have first : streak k x + 1 ≤ T := by
      unfold x visit
      rw [streak]
      split_ifs at room ⊢ <;> omega
    have second : streak k y ≤ T := by
      change streak k (node t.top.level :: x) ≤ T
      rw [streak]
      split_ifs <;> omega
    have ok := stopped_cons prev ((Nat.le_add_right ..).trans first)
    have ok' := stopped_cons ok second
    have start : streak k (reset t.top.level :: y) = 0 := by
      rw [streak,ite_eq_left low]
    refine ⟨ok,ok',ih gt.2 tr.2 rd.2 (stopped_cons ok' (start.le.trans (Nat.zero_le _))) ?_⟩
    change streak k (reset t.top.level :: y) + stretch k t ≤ T
    rw [start,zero_add,size]
    exact stretch_le hk v tr.2 rd.2

theorem long_strip (hk : k < N) (v : Live ops t)
    (gt : AllNodes (GateLE k) t) (tr : AllNodes (fun x => ¬ Eligible k x) t)
    (rd : AllNodes (fun x => ¬ Reducible x) t) :
    Every (Stopped k (3 * threshold Q N + 5)) t false [] := by
  apply suffix_bound hk v gt tr rd rfl
  · intro w hw
    rw [List.suffix_nil.mp hw]
    exact Nat.zero_le _
  change 0 + stretch k t ≤ _
  rw [zero_add]
  exact stretch_le hk v tr rd

#print axioms long_strip
end KiwiLean.P25b.Surgery.Picture
