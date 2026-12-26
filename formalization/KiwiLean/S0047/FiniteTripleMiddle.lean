import KiwiLean.S0047.FiniteTripleSlots

/-! Inserting two height-five columns between three high columns and a staircase. -/
namespace KiwiLean.S0047.FiniteCore.TripleCap
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive ShortTail YoungDiagram ColumnLR Contraction Shape Finset Twist
set_option maxHeartbeats 1500000


structure Middle (i : Fin 55) (ds : List ℕ) (a : ℕ) (l : List ℕ) : Prop where
  size : ds.sum + (a+l.sum) = i.val+10
  exists_blocks : ∃ (top bot u : List ℕ) (h : ℕ),
    ds = u ++ [10] ∧ u.length < a ∧ top.length = 3 ∧
    top++[5,5]++bot = finiteSourceRows i ∧
    Frame.Ordered top ∧ Frame.Ordered (top++[5,5]) ∧ Frame.Ordered bot ∧
    (∀ j ∈ bot, j ≤ 3) ∧ Packet 64 5 h top u ∧ Lower bot (a::l)

private theorem fixed (i : Fin 55) : (finiteSource i).transpose.rowLens = finiteSourceRows i := by
  rw [finiteSource_self_conjugate]
  have pos : ∀ i : Fin 55, ∀ j ∈ finiteSourceRows i, 0 < j := by decide +kernel
  exact rowLens_ofRowLens_eq_self (pos i)

theorem Middle.realize {i : Fin 55} {ds : List ℕ} {a w : ℕ} {l : List ℕ} (H : Middle i ds a l)
    {L : Fin w → ℕ} (fit : layout L = columnShape (a::l))
    (V : ℕ → Fin w → ℕ) (bits : ∀ j k, V j k ≤ 1) (counts : Counts V 0 ds) :
    Both (finiteSource i) (layout (fun j => blockLoad V 0 ds.length j+L j)).transpose := by
  obtain ⟨_,top,bot,u,h,rfl,tall,three,shape,T,E,B,small,up,low⟩ := H
  have down : Packet 64 4 5 [5,5] [10] :=
    rectangle (b:=2) (h:=5) (by decide) (by decide)
  have M : Frame.Ordered [5,5] := ⟨by decide,by decide⟩
  let β := columnShape top
  let γ := columnShape [5,5]
  let ε := columnShape (top++[5,5])
  let δ := columnShape bot
  have t : β.transpose.rowLens = top := col_read T.1 T.2
  have m : γ.transpose.rowLens = [5,5] := col_read M.1 M.2
  have e : ε.transpose.rowLens = top++[5,5] := col_read E.1 E.2
  have d : δ.transpose.rowLens = bot := col_read B.1 B.2
  have cols : β.transpose.rowLens++γ.transpose.rowLens=ε.transpose.rowLens := by rw [t,m,e]
  have full : ε.transpose.rowLens++δ.transpose.rowLens=(finiteSource i).transpose.rowLens := by
    rw [e,d,shape,fixed]
  have he : ε.colLen 0 ≤ 64 := by
    unfold ε
    rw [rev_append]
    exact hAdd_bounded down.1 up.1
  have ha : (finiteSource i).colLen 0 ≤ 64 := by
    rw [←length_rowLens,←finiteSource_self_conjugate i,fixed]
    have len : ∀ i : Fin 55, (finiteSourceRows i).length ≤ 64 := by decide +kernel
    exact len i
  have short (j : ℕ) (H : ε.transpose.rowLens.length ≤ j) :
      (finiteSource i).colLen j ≤ 3 := by
    rw [←rowLen_transpose,←readRow_rowLens,←full,readRow,List.getElem?_append_right H,d]
    by_cases h : j-ε.transpose.rowLens.length < bot.length
    · rw [List.getElem?_eq_getElem h]
      exact small _ (List.getElem_mem h)
    rw [List.getElem?_eq_none (by omega : bot.length ≤ j-ε.transpose.rowLens.length)]
    decide
  obtain ⟨cu,cl⟩ := counts_split counts
  obtain ⟨p,hp⟩ := up.2 V 0 bits cu
  obtain ⟨q,hq⟩ := down.2 V (0+u.length) bits cl
  obtain ⟨r,hr⟩ := low
  rw [←fit] at hr
  have high : a ≤ (layout L).colLen 0 := by rw [fit]; exact lower_height
  have ht := layout_height _ (block_bounded V 0 u.length bits)
  have joined := twisted_layout (k:=3) (h:=a) (L:=3) (U:=5)
    cols full (finiteSource_self_conjugate i) he ha short (by rw [t,three])
    (blockLoad V 0 u.length) (blockLoad V (0+u.length) [10].length)
    L (ht.trans_lt tall) high p q r
    (outputBand 64 5 h) (outputBand 64 4 5) (bottomLetters 3 64)
    (by decide) (fun _ x=>x.1) (fun _ x=>x.2) (fun _ x=>(by decide : 3 ≤ 4).trans_lt x.1)
    (fun _ x=>x) hp hq hr
  simpa only [List.length_append,block_append] using joined

#print axioms Middle.realize

end
end KiwiLean.S0047.FiniteCore.TripleCap
