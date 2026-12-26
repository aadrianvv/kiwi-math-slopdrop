import KiwiLean.S0047.FiniteTripleSlots

/-! A twisted allocation with a column cut at an arbitrary height.
The middle band may be empty. -/
namespace KiwiLean.S0047.FiniteCore.Prefix
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive YoungDiagram ColumnLR Contraction Shape Finset Twist TripleCap
set_option maxHeartbeats 1500000

def LowerAt (k : ℕ) (u c : List ℕ) :=
  ∃ p, Masked (bottomLetters k 64) (columnShape u) (columnShape c) p

theorem empty_packet (k : ℕ) : Packet 64 k k [] [] := by
  refine ⟨by rw [nil_height]; decide,?_⟩
  intro w V o bits counts
  change Within _ _ _ _ (layout (blockLoad V o 0))
  have eq : outputBand 64 k k = bottomLetters 0 64 := by
    funext j
    apply propext
    exact ⟨fun h => False.elim ((Nat.not_lt_of_ge h.2) h.1),
      fun h => False.elim (Nat.not_succ_le_zero _ h)⟩
  rw [empty_load,Within,eq]
  exact ⟨true,empty_mask 64⟩

structure Band (k : ℕ) (i : Fin 55) (ds : List ℕ) (a : ℕ) (l : List ℕ) : Prop where
  size : ds.sum + (a+l.sum) = i.val+10
  exists_blocks : ∃ f : Frame, f.top.length = k ∧ f.upper.length < a ∧
    f.top++f.mid++f.bot = finiteSourceRows i ∧ f.ds = ds ∧
    Frame.Ordered f.top ∧ Frame.Ordered f.mid ∧ Frame.Ordered (f.top++f.mid) ∧ Frame.Ordered f.bot ∧
    (∀ j ∈ f.bot, j ≤ k) ∧ k ≤ f.lo ∧ f.hi ≤ f.start ∧ f.lo ≤ f.start ∧
    Packet 64 f.start f.stop f.top f.upper ∧ Packet 64 f.lo f.hi f.mid f.lower ∧ LowerAt k f.bot (a::l)

theorem Band.realize {k : ℕ} {i : Fin 55} {ds : List ℕ} {a w : ℕ} {l : List ℕ} (H : Band k i ds a l)
    {L : Fin w → ℕ} (fit : layout L = columnShape (a::l))
    (V : ℕ → Fin w → ℕ) (bits : ∀ j k, V j k ≤ 1) (counts : Counts V 0 ds) :
    Both (finiteSource i) (layout (fun j => blockLoad V 0 ds.length j+L j)).transpose := by
  obtain ⟨_,f,two,tall,shape,rfl,T,M,E,B,small,lo,hi,levels,up,down,p,q⟩ := H
  have fixed (i : Fin 55) : (finiteSource i).transpose.rowLens = finiteSourceRows i := by
    rw [finiteSource_self_conjugate]
    have pos : ∀ i : Fin 55, ∀ j ∈ finiteSourceRows i, 0 < j := by decide +kernel
    exact rowLens_ofRowLens_eq_self (pos i)
  let β := columnShape f.top
  let γ := columnShape f.mid
  let ε := columnShape (f.top++f.mid)
  let δ := columnShape f.bot
  have t : β.transpose.rowLens = f.top := col_read T.1 T.2
  have m : γ.transpose.rowLens = f.mid := col_read M.1 M.2
  have e : ε.transpose.rowLens = f.top++f.mid := col_read E.1 E.2
  have d : δ.transpose.rowLens = f.bot := col_read B.1 B.2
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
  have bot (j : ℕ) (H : ε.transpose.rowLens.length ≤ j) :
      (finiteSource i).colLen j ≤ k := by
    rw [←rowLen_transpose,←readRow_rowLens,←full,readRow,List.getElem?_append_right H,d]
    by_cases h : j-ε.transpose.rowLens.length < f.bot.length
    · rw [List.getElem?_eq_getElem h]
      exact small _ (List.getElem_mem h)
    rw [List.getElem?_eq_none (by omega : f.bot.length ≤ j-ε.transpose.rowLens.length)]
    exact Nat.zero_le _
  obtain ⟨cu,cl⟩ := counts_split counts
  obtain ⟨pt,hp⟩ := up.2 V 0 bits cu
  obtain ⟨qt,hq⟩ := down.2 V (0+f.upper.length) bits cl
  have high : a ≤ (layout L).colLen 0 := by rw [fit];exact lower_height
  rw [←fit] at q
  have ht := layout_height _ (block_bounded V 0 f.upper.length bits)
  have joined := twisted_layout (k:=k) (h:=a) (L:=k) (U:=f.start)
    cols full (finiteSource_self_conjugate i) he ha bot (by rw [t,two])
    (blockLoad V 0 f.upper.length) (blockLoad V (0+f.upper.length) f.lower.length)
    L (ht.trans_lt tall) high pt qt p
    (outputBand 64 f.start f.stop) (outputBand 64 f.lo f.hi) (bottomLetters k 64)
    (by omega) (fun _ h=>h.1) (fun _ h=>h.2.trans hi) (fun _ h=>lo.trans_lt h.1)
    (fun _ h=>h) hp hq q
  simpa only [Frame.ds,List.length_append,block_append] using joined

theorem Band.transfer {k : ℕ} {μ : YoungDiagram} {i : Fin 55} {ds l r : List ℕ} {a : ℕ}
    (good : Band k i ds a l) (area : μ.card = i.val+10) (rows : μ.rowLens = r)
    (test : Slots ds (a::l) r) : Both (finiteSource i) μ :=
  transfer_layout good.size good.realize area rows test

theorem lower_double {c v w : List ℕ} (target : c.Perm (v++w)) (first : v.sum = 6)
    (second : w.sum = 6) : Lower [3,3,2,2,1,1] c := by
  have fit : (staircase 3).colLen 0 ≤ 64 := by rw [staircase_colLen];decide
  have tv : (columnShape v).card = (staircase 3).card := by
    rw [columnShape_card,first,staircase_card]
  have tw : (columnShape w).card = (staircase 3).card := by
    rw [columnShape_card,second,staircase_card]
  obtain ⟨p,h⟩ := bottom_cyclic_some (by decide : 1 ≤ 3) le_rfl fit (canonicalTableau _ tv)
  obtain ⟨q,g⟩ := bottom_cyclic_some (by decide : 1 ≤ 3) le_rfl fit (canonicalTableau _ tw)
  unfold Lower
  rw [Marked.perm_shape (show [3,3,2,2,1,1].Perm ([3,2,1]++[3,2,1]) by decide),
    Marked.perm_shape target,rev_append,rev_append,stair3]
  exact ⟨_,g.horizontal h (hAdd_bounded fit fit)⟩

#print axioms Band.transfer
#print axioms lower_double
end
end KiwiLean.S0047.FiniteCore.Prefix
