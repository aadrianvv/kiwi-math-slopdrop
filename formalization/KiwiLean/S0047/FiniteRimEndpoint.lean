import KiwiLean.S0047.SparseMN

/-! The converse to the sparse rim enumeration. Each arithmetic
endpoint in the row range produces one genuine removal, with degree
and sign determined before the successor list is constructed. -/
namespace KiwiLean.S0047
open Finset YoungDiagram

private theorem positive_rows (ν : YoungDiagram) (L : ℕ) (h : ν.colLen 0 ≤ L) :
    ((List.range L).map ν.rowLen).filter (0 < ·) = ν.rowLens := by
  induction L, h using Nat.le_induction with
  | base =>
    change ν.rowLens.filter _ = ν.rowLens
    exact List.filter_eq_self.mpr fun x hx => decide_eq_true (ν.pos_of_mem_rowLens x hx)
  | succ L hL ih =>
    rw [List.range_succ,List.map_append,List.filter_append,ih]
    simp [rowLen_eq_zero_of_colLen_le hL]

private theorem from_rows (f : ℕ → ℕ) (H : ℕ) (mono : Antitone f)
    (zero : ∀ i, H ≤ i → f i = 0) :
    ∃ ν : YoungDiagram, ν.rowLen = f ∧ ν.rowLens = ((List.range H).map f).filter (0 < ·) := by
  let l := (List.range H).map f
  have sort : l.SortedGE := by
    rw [List.sortedGE_iff_pairwise,List.pairwise_map]
    exact List.pairwise_le_range.imp fun h => mono h
  let ν := ofRowLens l sort
  have len : l.length = H := by simp [l]
  have high : ν.colLen 0 ≤ H := by
    by_contra! h
    obtain ⟨hl,_⟩ := mem_ofRowLens.mp (mem_iff_lt_colLen.mpr
      (show H < ν.colLen 0 from h) : (H,0) ∈ ν)
    change H < l.length at hl
    omega
  have eq : ν.rowLen = f := by
    funext i
    by_cases small : i < H
    · have E := rowLen_ofRowLens (hw:=sort) ⟨i,by omega⟩
      simpa only [l,Fin.getElem_fin,List.getElem_map,List.getElem_range] using E
    rw [rowLen_eq_zero_of_colLen_le (high.trans (by omega : H ≤ i)),zero _ (by omega)]
  exact ⟨ν,eq,by rw [←eq];exact (positive_rows ν H high).symm⟩

set_option maxHeartbeats 600000 in
theorem rim_of_endpoint (μ : YoungDiagram) {k a b : ℕ} (hb : b < μ.rowLens.length)
    (e : rimEndpoint μ.rowLens k a b) :
    ∃ ν : YoungDiagram, stripRowsAt μ.rowLens k a b = ν.rowLens ∧ μ.IsRimHook ν ∧
      μ.rimHookRows ν = Icc a b ∧ μ.card = ν.card+k := by
  simp only [rimEndpoint,readRow_rowLens] at e
  rw [length_rowLens] at hb
  obtain ⟨ab,lower,upper⟩ := e
  let f (i : ℕ) := if i < a ∨ b < i then μ.rowLen i else if i < b then μ.rowLen (i+1)-1
    else μ.rowLen a+(b-a)-k
  have mono : Antitone f := by
    apply antitone_nat_of_succ_le
    intro i
    have H := μ.rowLen_anti i (i+1) (by omega)
    have J := μ.rowLen_anti (i+1) (i+1+1) (by omega)
    by_cases h : i = b
    · subst i
      unfold f
      split_ifs <;> omega
    by_cases h' : i+1 = b
    · subst b
      unfold f
      split_ifs <;> omega
    unfold f
    split_ifs <;> omega
  obtain ⟨ν,E,R⟩ := from_rows f (μ.colLen 0) mono (by
    intro i hi
    simp [f,show b < i by omega,rowLen_eq_zero_of_colLen_le hi])
  have eq : stripRowsAt μ.rowLens k a b = ν.rowLens := by
    simp only [R,stripRowsAt,readRow_rowLens,length_rowLens,f]
  have rows : μ.rimHookRows ν = Icc a b := by
    ext i
    rw [mem_rimHookRows,mem_Icc,E]
    have H := μ.rowLen_anti i (i+1) (by omega)
    by_cases h : i = b
    · subst i
      unfold f
      split_ifs <;> omega
    by_cases h' : i < b
    · have pos : 0 < μ.rowLen (i+1) := mem_iff_lt_rowLen.mp
        (mem_iff_lt_colLen.mpr (by omega : i+1 < μ.colLen 0))
      unfold f
      split_ifs <;> omega
    unfold f
    split_ifs <;> omega
  have hook : μ.IsRimHook ν := by
    apply (rowRimTest_rowLens μ ν).mp
    simp only [rowRimTest,changedRows_rowLens,rows,decide_eq_true_eq,readRow_rowLens,mem_Icc,E]
    refine ⟨?_,⟨a,⟨le_rfl,ab⟩,b,⟨ab,le_rfl⟩,rfl⟩,?_⟩
    · intro i _
      have H := μ.rowLen_anti i (i+1) (by omega)
      by_cases h : i = b
      · subst i;unfold f;split_ifs <;> omega
      unfold f;split_ifs <;> omega
    intro i hi hj
    have pos : 0 < μ.rowLen (i+1) := mem_iff_lt_rowLen.mp
      (mem_iff_lt_colLen.mpr (by omega : i+1 < μ.colLen 0))
    unfold f
    split_ifs <;> omega
  refine ⟨ν,eq,hook,rows,?_⟩
  have size := hook.card_add_rowLen rows
  rw [E] at size
  unfold f at size
  split_ifs at size <;> omega

#print axioms rim_of_endpoint
end KiwiLean.S0047
