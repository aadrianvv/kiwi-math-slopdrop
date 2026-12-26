import TauCeti.Combinatorics.Young.Interlacing
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Horizontal Pieri is strictly triangular by the number of cells below
the first row. No form of a symmetric-function creation formula is needed:
among interlacing outputs with prescribed total size, equality in the
depth bound identifies at most ONE Young diagram, namely the diagram with
the given input as its literal tail. -/
namespace KiwiLean.S0047.BlockSkew
open Finset YoungDiagram

def lowerDepth (q : YoungDiagram) := q.card - q.rowLen 0

private theorem depth_sum {q : YoungDiagram} {N : ℕ} (h : q.colLen 0 ≤ N+1) :
    lowerDepth q = ∑ i ∈ range N, q.rowLen (i+1) := by
  have E := card_eq_sum_range_rowLen q h
  rw [Finset.sum_range_succ'] at E
  unfold lowerDepth
  omega

private theorem first_plus_depth (q : YoungDiagram) : q.rowLen 0+lowerDepth q=q.card := by
  have E := card_eq_sum_range_rowLen q (N:=q.colLen 0+1) (by omega)
  rw [Finset.sum_range_succ'] at E
  unfold lowerDepth
  omega

theorem pieri_depth_le {q s : YoungDiagram} (h : q.InterlacedBy s) : lowerDepth q ≤ s.card := by
  let N := max (q.colLen 0) (s.colLen 0)
  rw [depth_sum (N:=N) (le_trans (le_max_left ..) (Nat.le_succ N)),
      card_eq_sum_range_rowLen s (N:=N) (le_max_right ..)]
  exact Finset.sum_le_sum fun i _ => h.rowLen_succ_le i

theorem equal_depth_tail {q s : YoungDiagram} (h : q.InterlacedBy s) (full : lowerDepth q=s.card)
    (i : ℕ) : q.rowLen (i+1)=s.rowLen i := by
  let N := max (max (q.colLen 0) (s.colLen 0)) (i+1)
  have qN : q.colLen 0 ≤ N+1 := le_trans ((le_max_left ..).trans (le_max_left ..)) (Nat.le_succ N)
  have sN : s.colLen 0 ≤ N := (le_max_right ..).trans (le_max_left ..)
  have iN : i<N := lt_of_lt_of_le (Nat.lt_succ_self i) (le_max_right ..)
  have E := (depth_sum (q:=q) qN).symm.trans (full.trans (card_eq_sum_range_rowLen s sN))
  by_contra ne
  exact (not_lt_of_ge E.ge) (Finset.sum_lt_sum (fun j _ => h.rowLen_succ_le j)
    ⟨i,Finset.mem_range.mpr iN,lt_of_le_of_ne (h.rowLen_succ_le i) ne⟩)

theorem maximal_pieri_unique {q w s : YoungDiagram} (qH : q.InterlacedBy s) (wH : w.InterlacedBy s)
    (total : q.card=w.card) (qE : lowerDepth q=s.card) (wE : lowerDepth w=s.card) : q=w := by
  have eq (i : ℕ) : q.rowLen i=w.rowLen i := by
    cases i with
    | zero =>
      have A := first_plus_depth q
      have B := first_plus_depth w
      omega
    | succ i => exact (equal_depth_tail qH qE i).trans (equal_depth_tail wH wE i).symm
  exact le_antisymm (le_of_forall_rowLen_le fun i => (eq i).le)
    (le_of_forall_rowLen_le fun i => (eq i).ge)

theorem off_diagonal_pieri {q w s : YoungDiagram} (qH : q.InterlacedBy s) (wH : w.InterlacedBy s)
    (total : q.card=w.card) (wE : lowerDepth w=s.card) (ne : q≠w) : lowerDepth q < s.card :=
  lt_of_le_of_ne (pieri_depth_le qH) (fun qE => ne (maximal_pieri_unique qH wH total qE wE))

theorem interlaced_by_own_tail {q s : YoungDiagram}
    (tail : ∀ i, q.rowLen (i+1)=s.rowLen i) : q.InterlacedBy s := by
  rw [interlacedBy_iff]
  intro i
  refine ⟨(tail i).le,?_⟩
  rw [←tail i]
  exact q.rowLen_anti i (i+1) (Nat.le_succ _)

#print axioms maximal_pieri_unique
#print axioms off_diagonal_pieri
end KiwiLean.S0047.BlockSkew
