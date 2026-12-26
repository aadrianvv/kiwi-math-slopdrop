import KiwiLean.S0047.FiniteTripleLower

/-! Twisted transfer with the first three columns separated from the lower band at height three. -/
namespace KiwiLean.S0047.FiniteCore.TripleCap
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive ShortTail YoungDiagram ColumnLR Contraction Shape Finset Twist
set_option maxHeartbeats 1500000


structure Band (i : Fin 55) (ds : List ℕ) (a : ℕ) (l : List ℕ) : Prop where
  size : ds.sum + (a + l.sum) = i.val+10
  tall : ds.length < a
  exists_blocks : ∃ (t u : List ℕ) (c d : ℕ), 3 ≤ c ∧ t.length = 3 ∧ t++u = finiteSourceRows i ∧
    Frame.Ordered t ∧ Frame.Ordered u ∧ (∀ j ∈ u, j ≤ 3) ∧
    Packet 64 c d t ds ∧ Lower u (a::l)

theorem Band.realize {i : Fin 55} {ds : List ℕ} {a w : ℕ} {l : List ℕ} (H : Band i ds a l)
    {L : Fin w → ℕ} (fit : layout L = columnShape (a::l))
    (V : ℕ → Fin w → ℕ) (bits : ∀ j k, V j k ≤ 1) (counts : Counts V 0 ds) :
    Both (finiteSource i) (layout (fun j => blockLoad V 0 ds.length j+L j)).transpose := by
  obtain ⟨_,tall,t,u,c,d,cl,len,e,T,U,small,up,down⟩ := H
  let β := columnShape t
  let δ := columnShape u
  have B : β.transpose.rowLens = t := col_read T.1 T.2
  have D : δ.transpose.rowLens = u := col_read U.1 U.2
  have cols : β.transpose.rowLens ++ (columnShape []).transpose.rowLens = β.transpose.rowLens := by
    rw [col_read (s:=[]) (by decide) (by simp),List.append_nil]
  have full : β.transpose.rowLens++δ.transpose.rowLens=(finiteSource i).transpose.rowLens := by
    rw [B,D,e,finiteSource_self_conjugate]
    have pos : ∀ i : Fin 55, ∀ j ∈ finiteSourceRows i, 0 < j := by decide +kernel
    exact (rowLens_ofRowLens_eq_self (pos i)).symm
  have ha : (finiteSource i).colLen 0 ≤ 64 := by
    rw [←length_rowLens,←finiteSource_self_conjugate i,←full,B,D,e]
    have K : ∀ i : Fin 55, (finiteSourceRows i).length ≤ 64 := by decide +kernel
    exact K i
  have bot (j : ℕ) (H : β.transpose.rowLens.length ≤ j) :
      (finiteSource i).colLen j ≤ 3 := by
    rw [←rowLen_transpose,←readRow_rowLens,←full,readRow,List.getElem?_append_right H,D]
    by_cases h : j-β.transpose.rowLens.length < u.length
    · rw [List.getElem?_eq_getElem h]
      exact small _ (List.getElem_mem h)
    rw [List.getElem?_eq_none (by omega : u.length ≤ j-β.transpose.rowLens.length)]
    decide
  obtain ⟨p,hp⟩ := up.2 V 0 bits counts
  obtain ⟨q,hq⟩ := down
  rw [←fit] at hq
  have A : a ≤ (layout L).colLen 0 := by
    rw [fit]
    exact lower_height
  have ht := layout_height _ (block_bounded V 0 ds.length bits)
  have M : Masked (bottomLetters 0 64) (columnShape []) (layout (blockLoad V 0 0)) true := by
    rw [empty_load];exact empty_mask 64
  have joined := twisted_layout (k:=3) (h:=a) (L:=3) (U:=3)
    cols full (finiteSource_self_conjugate i) up.1 ha bot (by rw [B,len])
    (blockLoad V 0 ds.length) (blockLoad V 0 0) L
    (ht.trans_lt tall) A p true q (outputBand 64 c d) (bottomLetters 0 64) (bottomLetters 3 64)
    le_rfl (fun _ h => cl.trans_lt h.1) (fun _ h => (h.trans (by decide : 0 ≤ 3)))
    (fun _ h => False.elim (Nat.not_succ_le_zero _ h)) (fun _ h=>h) hp M hq
  have Z (j) : blockLoad V 0 0 j = 0 := by simp [blockLoad]
  simpa only [Z,add_zero] using joined

#print axioms Band.realize

end
end KiwiLean.S0047.FiniteCore.TripleCap
