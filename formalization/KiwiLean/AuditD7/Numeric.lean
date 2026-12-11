import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.List.Sublists
import Mathlib.Data.Fin.VecNotation

namespace KiwiLean.AuditD7

def rowType : Fin 15 → Fin 11 :=
  ![0,1,2,3,4,5,6,7,8,8,9,10,10,10,10]

def seed0 (i : Fin 15) (j : Fin 6) : ℤ :=
  if j.val = 0 then 1
  else if (rowType i).val = 2*j.val-1 then 1
  else if (rowType i).val = 2*j.val then 2 else 0

def seed (i : Fin 15) (j : Fin 6) : ℤ :=
  if j.val = 5 then seed0 i j
  else seed0 i j - (if j.val = 0 then 100 else 1) * seed0 i 5

def detRec : (n : ℕ) → Matrix (Fin n) (Fin n) ℤ → ℤ
  | 0, _ => 1
  | n+1, M => ∑ j : Fin (n+1), if M 0 j = 0 then 0 else
      (-1 : ℤ) ^ j.val * M 0 j * detRec n (M.submatrix Fin.succ j.succAbove)

theorem detRec_eq : ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℤ), detRec n M = M.det
  | 0, M => by simp [detRec]
  | n+1, M => by
    rw [Matrix.det_succ_row_zero, detRec]
    apply Finset.sum_congr rfl
    intro j _
    rw [detRec_eq]
    split <;> simp_all

def detOfRowList (n : ℕ) (s : List (Fin 15)) : ℤ :=
  detRec n (fun i j => seed (s[i.val]?.getD 0) ⟨j.val % 6, Nat.mod_lt _ (by decide)⟩)

def goodRowsB (n : ℕ) (s : List (Fin 15)) : Bool :=
  if (s.map rowType).Nodup then decide (detOfRowList n s ≠ 0) else false

def slab (n start len : ℕ) : List (List (Fin 15)) :=
  (((List.finRange 15).sublistsLen n).drop start).take len

def slabCounts (n start len : ℕ) : ℕ × ℕ :=
  let ss := slab n start len
  (ss.countP (goodRowsB n), ss.countP (fun s => goodRowsB n s && s.contains 0))

theorem slab_split (n s a b : ℕ) :
    slabCounts n s (a+b) =
      let x := slabCounts n s a
      let y := slabCounts n (s+a) b
      (x.1+y.1, x.2+y.2) := by
  simp [slabCounts, slab, List.take_add, List.drop_drop, List.countP_append]

#print axioms slab_split
end KiwiLean.AuditD7
