module

public import Mathlib.Data.List.Basic
public import Mathlib.Tactic

@[expose] public section

namespace KiwiLean.Wave44_5

def IsBorder {A : Type*} (w : List A) (m : ℕ) : Prop :=
  0 < m ∧ m < w.length ∧ w.take m = w.drop (w.length-m)

def IsShortestBorder {A : Type*} (w : List A) (m : ℕ) : Prop :=
  IsBorder w m ∧ ∀ k < m, ¬ IsBorder w k

def Unbordered {A : Type*} (w : List A) : Prop := ∀ m, ¬ IsBorder w m

def HasPeriod {A : Type*} (w : List A) (d : ℕ) : Prop :=
  ∀ i (hi : d+i < w.length), w[d+i] = w[i]'(by omega)

theorem border_iff_period {A : Type*} (w : List A) (m : ℕ) (hm : 0 < m)
    (hml : m < w.length) : IsBorder w m ↔ HasPeriod w (w.length-m) := by
  constructor
  · intro H i hi
    have Hlen : (w.take m).length = m := by simp [Nat.min_eq_left hml.le]
    have ht : i < (w.take m).length := by omega
    have hd : i < (w.drop (w.length-m)).length := by rw [← H.2.2]; exact ht
    have h := List.getElem_of_eq H.2.2 ht
    simpa only [List.getElem_take,List.getElem_drop] using h.symm
  · intro H
    refine ⟨hm,hml,List.ext_getElem ?_ ?_⟩
    · simp [Nat.min_eq_left hml.le]
      omega
    · intro i ht hd
      simp only [List.getElem_take,List.getElem_drop]
      exact (H i (by simp only [List.length_drop] at hd; omega)).symm

theorem period_double {A : Type*} {w : List A} {d : ℕ}
    (h : HasPeriod w d) : HasPeriod w (2*d) := by
  intro i hi
  have H := h (d+i) (by omega)
  have H' := h i (by omega)
  have HH := H.trans H'
  have he : 2*d+i = d+(d+i) := by omega
  simpa only [he] using HH

/-- Twice a shortest proper positive border fits inside the word. -/
theorem shortest_border_at_most_half {A : Type*} {w : List A} {m : ℕ}
    (h : IsShortestBorder w m) : 2*m ≤ w.length := by
  by_contra! hbad
  let d := w.length-m
  have hd : 0 < d := by have := h.1.2.1; dsimp [d]; omega
  have hm := h.1.2.1
  have hd' : 2*d < w.length := by dsimp [d]; omega
  let k := w.length-2*d
  have hk : 0 < k := by dsimp [k]; omega
  have hkm : k < m := by dsimp [k,d]; omega
  have he : w.length-k = 2*d := by dsimp [k]; omega
  have H := period_double ((border_iff_period w m h.1.1 hm).mp h.1)
  apply h.2 k hkm
  apply (border_iff_period w k hk (hkm.trans hm)).mpr
  rwa [he]

/-- A shorter border of the shortest border would also border the whole word. -/
theorem prefix_of_shortest_is_unbordered {A : Type*} {w : List A} {m : ℕ}
    (h : IsShortestBorder w m) : Unbordered (w.take m) := by
  intro k hk
  have hm := h.1.2.1
  have hml : (w.take m).length = m := by simp [Nat.min_eq_left hm.le]
  have hkm : k < m := by simpa [hml] using hk.2.1
  apply h.2 k hkm
  refine ⟨hk.1,hkm.trans hm,?_⟩
  have hpre : (w.take m).take k = w.take k := by rw [List.take_take,Nat.min_eq_left hkm.le]
  have hsuf : (w.take m).drop (m-k) = w.drop (w.length-k) := by
    rw [h.1.2.2,List.drop_drop]
    congr 1
    omega
  simpa only [hml,hpre,hsuf] using hk.2.2


theorem shortestBorder_decomposition {A : Type*} (w : List A) {m : ℕ}
    (h : IsShortestBorder w m) :
    let u := w.take m
    let v := (w.drop m).take (w.length-2*m)
    w = u ++ v ++ u ∧ u.length = m ∧ v.length = w.length-2*m ∧ Unbordered u := by
  let u := w.take m
  let v := (w.drop m).take (w.length-2*m)
  have hh := shortest_border_at_most_half h
  have H := List.take_append_drop (w.length-2*m) (w.drop m)
  have H' := List.take_append_drop m w
  have hdrop : (w.drop m).drop (w.length-2*m) = u := by
    change (w.drop m).drop (w.length-2*m) = w.take m
    rw [h.1.2.2,List.drop_drop]
    congr 1
    omega
  rw [hdrop] at H
  refine ⟨?_,?_,?_,prefix_of_shortest_is_unbordered h⟩
  · change w = u ++ v ++ u
    rw [List.append_assoc]
    exact H'.symm.trans (congrArg (u ++ ·) H.symm)
  · simp [Nat.min_eq_left h.1.2.1.le]
  · have hh' : w.length-2*m ≤ (w.drop m).length := by simp; omega
    rw [List.length_take,Nat.min_eq_left hh']

/-- Conversely, repeating an unbordered word around any free middle
makes its length the first border of the assembled word. -/
theorem shortestBorder_of_repeat {A : Type*} (u v : List A)
    (hu : Unbordered u) (hp : 0 < u.length) :
    IsShortestBorder (u ++ v ++ u) u.length := by
  let w := u ++ v ++ u
  have hl : w.length = u.length + v.length + u.length := by simp [w,Nat.add_assoc]
  have hP (k : ℕ) (hk : k ≤ u.length) : w.take k = u.take k := by
    simp only [w,List.append_assoc,List.take_append_of_le_length hk]
  have hS (k : ℕ) (hk : k ≤ u.length) : w.drop (w.length-k) = u.drop (u.length-k) := by
    have H : w.length-k = (u++v).length+(u.length-k) := by
      rw [hl,List.length_append]
      omega
    rw [H]
    change ((u++v)++u).drop ((u++v).length+(u.length-k)) = _
    rw [← List.drop_drop, List.drop_append_length]
  change IsShortestBorder w u.length
  refine ⟨⟨hp,by omega,?_⟩,?_⟩
  · rw [hP _ le_rfl,hS _ le_rfl,List.take_length,Nat.sub_self,List.drop_zero]
  · intro k hk H
    exact hu k ⟨H.1,hk,by rw [← hP k hk.le,← hS k hk.le]; exact H.2.2⟩

#print axioms shortest_border_at_most_half
#print axioms prefix_of_shortest_is_unbordered
#print axioms shortestBorder_decomposition
#print axioms shortestBorder_of_repeat
end KiwiLean.Wave44_5
