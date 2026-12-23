import KiwiLean.R412.SearchTapePerceptron
import KiwiLean.R412.SearchTapePivot

/-! Mapping a bounded arithmetic operation across concrete named rows,
and recovering the exact physical object selected by the stable frequency
pivot, in the same order used by the logical feasibility scan. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork
open Adaptive Adaptive.Rescale
variable {ι : Type} {m : ℕ}

def updateTable (f : TapeRow m→TapeRow m×ℕ) (ls : List (ι×TapeRow m)) :=
  gather (fun p => let t:=f p.2; ((p.1,t.1),t.2+2)) ls

theorem update_names (f : TapeRow m→TapeRow m×ℕ) (ls : List (ι×TapeRow m)) :
    (updateTable f ls).1.map Prod.fst=ls.map Prod.fst := by
  simp [updateTable,gather_rows,List.map_map,Function.comp_def]

theorem update_len (f : TapeRow m→TapeRow m×ℕ) (ls : List (ι×TapeRow m)) :
    (updateTable f ls).1.length=ls.length := by simp [updateTable,gather_rows]

theorem update_aligned (a b : ι→Point m) (ls : List (ι×TapeRow m)) (rows : AlignedRows a ls)
    (f : TapeRow m→TapeRow m×ℕ) (op : ∀p∈ls,p.2.point=a p.1 → p.2.ok →
      (f p.2).1.point=b p.1 ∧ (f p.2).1.ok) : AlignedRows b (updateTable f ls).1 := by
  intro u hu
  rw [updateTable,gather_rows,List.mem_map] at hu
  obtain ⟨p,hp,rfl⟩:=hu
  exact op p hp (rows p hp).1 (rows p hp).2

theorem update_bill (f : TapeRow m→TapeRow m×ℕ) (ls : List (ι×TapeRow m))
    (W : ℕ) (e : ∀p∈ls,(f p.2).2≤W) : (updateTable f ls).2≤1+ls.length*(W+5) := by
  apply gather_cost _ _ (W+2)
  intro p hp; exact Nat.add_le_add_right (e p hp) 2

def chosenRow {α : Type} (eq : ι→ι→Bool×ℕ) (hist : List ι) (ls : List (ι×α)) (b : ι×α) :=
  let p:=topRow eq hist ls
  ((p.1.map Prod.fst).getD b,p.2+3)

theorem chosenRow_spec [DecidableEq ι] {α : Type} (eq : ι→ι→Bool×ℕ)
    (e : ∀j i,(eq j i).1=true ↔ j=i) (hist : List ι) (ls : List (ι×α)) (b : ι×α) (hb : b∈ls) :
    (chosenRow eq hist ls b).1∈ls ∧ (chosenRow eq hist ls b).1.1=pivot (ls.map Prod.fst) hist b.1 := by
  let t:=topRow eq hist ls
  have H := topRow_spec eq e hist ls
  change t.1.map (fun p=>p.1.1)=(ls.map Prod.fst).argmax (fun i=>hist.count i) ∧ _ at H
  change (t.1.map Prod.fst).getD b∈ls ∧ ((t.1.map Prod.fst).getD b).1=pivot (ls.map Prod.fst) hist b.1
  unfold pivot; rw [←H.1]
  cases k : t.1 with
  | none => exact ⟨hb,rfl⟩
  | some z => exact ⟨(H.2 z k).1,rfl⟩

#print axioms update_aligned
#print axioms chosenRow_spec
end KiwiLean.R412.BitWork
