import KiwiLean.WestDiagonal.WestEGF
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Tactic

namespace KiwiLean.Wave56_7

theorem westCountP_filter (L : List (List Nat)) (p q : List Nat → Bool) :
    (L.filter p).countP q = L.countP (fun w => p w && q w) := by
  induction L with
  | nil => rfl
  | cons a xs ih =>
    cases hp : p a <;> cases hq : q a <;> simp [hp,hq,ih]

theorem westCountP_as_sum {α : Type*} (L : List α) (p : α → Bool) :
    L.countP p = (L.map fun x => if p x then 1 else 0).sum := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [List.countP_cons,ih,Nat.add_comm]

private theorem west_sum_swap {α β : Type*} (L : List α) (K : List β) (f : α → β → Nat) :
    (L.map fun a => (K.map (f a)).sum).sum =
      (K.map fun b => (L.map fun a => f a b).sum).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons,List.sum_cons,ih,← List.sum_map_add]

theorem westInsertAll_eq {α : Type*} (a : α) (w : List α) :
    List.permutations'Aux a w =
      (List.range (w.length+1)).map (fun i => w.insertIdx i a) := by
  apply List.ext_getElem
  · simp [List.length_permutations'Aux]
  · intro j h₁ h₂
    simp [List.getElem_permutations'Aux]

def westSliceCount (n i : Nat) (p : List Nat → Bool) : Nat :=
  ((List.range' 2 n).permutations'.map (fun w => w.insertIdx i 1)).countP p

theorem westCountP_by_insert (n : Nat) (p : List Nat → Bool) :
    (westPermutations (n+1)).countP p =
      ((List.range (n+1)).map (fun i => westSliceCount n i p)).sum := by
  unfold westPermutations westSliceCount
  rw [List.range'_succ,List.permutations',List.countP_flatMap]
  simp only [List.countP_map]
  have H (w : List Nat) (hw : w ∈ (List.range' 2 n).permutations') :
      (List.permutations'Aux 1 w).countP p =
        ((List.range (n+1)).map (fun i => if p (w.insertIdx i 1) then 1 else 0)).sum := by
    have hl := (List.mem_permutations'.mp hw).length_eq.trans (List.length_range' ..)
    simp only [westInsertAll_eq,hl,westCountP_as_sum,List.map_map,Function.comp_def]
  change ((List.range' 2 n).permutations'.map (fun w => (List.permutations'Aux 1 w).countP p)).sum = _
  have E := List.map_congr_left (fun w hw => H w hw)
  rw [E,west_sum_swap]
  simp only [westCountP_as_sum,Function.comp_apply]

def westSevenSlice (i : Nat) : List Nat :=
  (List.range 7).map (fun d => westSliceCount 6 i
    (fun w => decide ((westStackSort^[3]) w = List.range' 1 7) && decide (westDescents w = d)))

theorem westSevenChunk_elim (d : Nat) :
    ((westSortableWords 7 3).countP fun w => decide (westDescents w = d)) =
      ((List.range 7).map fun i => westSliceCount 6 i
        (fun w => decide ((westStackSort^[3]) w = List.range' 1 7) && decide (westDescents w = d))).sum := by
  rw [westSortableWords,westCountP_filter,westCountP_by_insert]

#print axioms westSevenChunk_elim
end KiwiLean.Wave56_7
