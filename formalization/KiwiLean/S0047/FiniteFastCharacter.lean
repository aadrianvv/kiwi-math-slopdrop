import KiwiLean.S0047.FiniteEndpointCharacter
import KiwiLean.S0047.FiniteShortPrefix

/-! Direct recursion on the cycle list with a single identity terminal.
The hook product uses a row at a time and the height of each column is
read directly from the list of lengths. -/
namespace KiwiLean.S0047
open Finset YoungDiagram OAI.Saxl OAI.Saxl.Columns

def listHook (u : List ℕ) (i j : ℕ) :=
  (readRow u i - j - 1) + (u.countP (fun n => decide (j<n)) - i - 1) + 1

def listDimension (u : List ℕ) : ℤ :=
  (u.sum.factorial / ((List.range u.length).map fun i =>
    ((List.range (readRow u i)).map (listHook u i)).prod).prod : ℕ)

private theorem listProd_range (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).prod = ∏ i ∈ range n, f i := by
  rw [←List.prod_toFinset _ List.nodup_range,List.toFinset_range]

theorem listDimension_eq (μ : YoungDiagram) :
    listDimension μ.rowLens = hookRowDimension μ.rowLens := by
  let u := μ.rowLens
  let R (i : ℕ) := ({i} : Finset ℕ) ×ˢ range (readRow u i)
  have D : ∀ i ∈ range u.length, ∀ j ∈ range u.length, i ≠ j → Disjoint (R i) (R j) := by
    intro i _ j _ ij
    simp only [disjoint_left,R,mem_product,mem_singleton]
    intro c hi hj
    exact ij (hi.1.symm.trans hj.1)
  have E : μ.cells = (range u.length).biUnion R := by
    ext ⟨i,j⟩
    simp only [mem_cells,mem_iff_lt_rowLen,mem_biUnion,mem_range,R,mem_product,mem_singleton,
      u,readRow_rowLens,length_rowLens]
    constructor
    · intro hj
      exact ⟨i,mem_iff_lt_colLen.mp (show (i,0) ∈ μ from mem_iff_lt_rowLen.mpr (by omega)),rfl,hj⟩
    · rintro ⟨_,_,rfl,hj⟩
      exact hj
  have C : YoungDiagram.cellsOfRowLens u = μ.cells :=
    congrArg YoungDiagram.cells ofRowLens_to_rowLens_eq_self
  have A (i j : ℕ) : listHook u i j = hookAt u (i,j) := by
    have B := Shape.original_columns μ.transpose
    rw [transpose_transpose] at B
    have H : u.countP (fun n => decide (j<n)) = μ.colLen j := by
      rw [←rowLen_transpose,←B,columnShape_rowLen]
    simp only [listHook,hookAt,H,u,columnCount_rowLens]
  change listDimension u = hookRowDimension u
  simp only [listDimension,hookRowDimension,listProd_range,C,E,prod_biUnion D,R,
    prod_product,prod_singleton,A]

def listRim (F : List ℕ → ℤ) (u : List ℕ) (k : ℕ) : ℤ :=
  ((List.range u.length).map fun a =>
    ((List.range u.length).map fun b =>
      if rimEndpoint u k a b then (-1:ℤ)^(b-a) * F (stripRowsAt u k a b) else 0).sum).sum

private theorem listSum_range (n : ℕ) (f : ℕ → ℤ) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  rw [←List.sum_toFinset _ List.nodup_range,List.toFinset_range]

theorem listRim_eq (F : RowEvaluator) (u : List ℕ) (k : ℕ) (s : List ℕ) :
    listRim (fun v => F v s) u k =
      ∑ z ∈ endPairs u k, (-1:ℤ)^(z.2-z.1) * F (stripRowsAt u k z.1 z.2) s := by
  simp only [listRim,endPairs,sum_filter,sum_product,listSum_range]

def directEndpoint (u c : List ℕ) : ℤ :=
  if c.sum ≤ 10 then tenChar u c else
  if c = List.replicate c.sum 1 then listDimension u else
  match c with
  | [] => if u=[] then 1 else 0
  | k::s => listRim (fun v => directEndpoint v s) u k
termination_by structural c

theorem directEndpoint_correct (N : ℕ) : RowEvaluatorCorrect N directEndpoint := by
  induction N with
  | zero =>
    intro c u hn hc hu
    rw [directEndpoint.eq_def,ite_eq_left (by omega : c.sum ≤ 10)]
    exact tenChar_eq_mnRows (by omega) hc hu
  | succ N ih =>
    intro c u hn hc hu
    rw [directEndpoint.eq_def]
    split
    · exact tenChar_eq_mnRows (by omega) hc hu
    have V := (mem_partitionRows _ _ _).mp hu
    let μ := ofRowLens u V.2.1
    have E : μ.rowLens = u := rowLens_ofRowLens_eq_self (fun x hx => (V.2.2 _ hx).1)
    have size : μ.card = c.sum := by rw [←sum_rowLens_eq_card,E,V.1]
    split
    · rename_i h
      rw [←E,listDimension_eq]
      apply Eq.trans _ (withHookTerminal_correct (endpointLift_correct ih) c μ.rowLens (by omega) hc (E.symm ▸ hu))
      rw [withHookTerminal,ite_eq_left h]
    cases c with
    | nil => simp_all
    | cons k s =>
      have h := (mem_partitionRows _ _ _).mp hc
      have hk := (h.2.2 k List.mem_cons_self).1
      have hs : s.sum ≤ N := by simp only [List.sum_cons] at hn; omega
      have hc' : s ∈ partitionRows s.sum s.sum := (mem_partitionRows _ _ _).mpr
        ⟨rfl,(List.sortedGE_cons.mp h.2.1).2,fun x hx =>
          ⟨(h.2.2 x (List.mem_cons_of_mem k hx)).1,List.le_sum_of_mem hx⟩⟩
      rw [mnRows_eq_sparse _ _ _ (by simpa only [List.sum_cons] using V)]
      change listRim (fun v => directEndpoint v s) u k = _
      rw [←E,listRim_eq directEndpoint μ.rowLens k s,←sparse_endpoints (μ:=μ) (k:=k) s (by simpa only [List.sum_cons] using size)]
      exact sum_congr rfl fun v hv => congrArg (rowRimWeight μ.rowLens v * ·) (ih _ _ hs hc'
        ((mem_partitionRows _ _ _).mpr (mem_filter.mp hv).2.1))

#print axioms directEndpoint_correct
end KiwiLean.S0047
