import KiwiLean.S0047.FiniteTwistEnds

/-! A finite diagram is split into its two largest columns, the
intervening height intervals, and the columns of heights one and two. -/
namespace KiwiLean.S0047.FiniteCore.Twist
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram ColumnLR Contraction Shape Finset
set_option maxHeartbeats 1500000

structure Frame where
  top : List ℕ
  mid : List ℕ
  bot : List ℕ
  extra : List ℕ
  upper : List ℕ
  lower : List ℕ
  lo : ℕ
  hi : ℕ
  start : ℕ
  stop : ℕ

namespace Frame

def ds (f : Frame) := f.upper ++ f.lower

def Ordered (s : List ℕ) : Prop := s.SortedGE ∧ ∀ j ∈ s, 0 < j

instance (s : List ℕ) : Decidable (Ordered s) := by unfold Ordered;infer_instance

def Check (f : Frame) (i : Fin 55) : Prop :=
  f.top.length = 2 ∧ f.top++f.mid++f.bot = finiteSourceRows i ∧
  Ordered f.top ∧ Ordered f.mid ∧ Ordered (f.top++f.mid) ∧ Ordered f.bot ∧
  (∀ j ∈ f.bot, j ≤ 2) ∧ f.bot.Perm (f.extra++[2,1]) ∧ (∀ j ∈ f.extra, j ≤ 2) ∧
  2 ≤ f.lo ∧ f.hi ≤ f.start ∧ f.lo ≤ f.start ∧
  f.extra.sum ≤ 4 ∧ f.ds.sum + (3+f.extra.sum) = i.val+10

instance (f : Frame) (i : Fin 55) : Decidable (f.Check i) := by unfold Check;infer_instance

def Good (f : Frame) (i : Fin 55) : Prop :=
  f.Check i ∧ Packet 64 f.start f.stop f.top f.upper ∧ Packet 64 f.lo f.hi f.mid f.lower

private theorem fixed (i : Fin 55) : (finiteSource i).transpose.rowLens = finiteSourceRows i := by
  rw [finiteSource_self_conjugate]
  have pos : ∀ i : Fin 55, ∀ j ∈ finiteSourceRows i, 0 < j := by decide +kernel
  exact rowLens_ofRowLens_eq_self (pos i)

theorem realize {i : Fin 55} {f : Frame} (good : f.Good i)
    {w a b : ℕ} (size : a+b = 3) (fit : f.extra.sum ≤ w) (tall : f.upper.length < a)
    (V : ℕ → Fin (w+2) → ℕ) (bits : ∀ j k, V j k ≤ 1) (counts : Counts V 0 f.ds) :
    Both (finiteSource i) (layout (fun j => blockLoad V 0 f.ds.length j+
      slimBottom (w:=w) a b f.extra.sum j)).transpose := by
  obtain ⟨⟨two,shape,T,M,E,B,small,perm,bound,lo,hi,levels,_,_⟩,up,down⟩ := good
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
      (finiteSource i).colLen j ≤ 2 := by
    rw [←rowLen_transpose,←readRow_rowLens,←full,readRow,List.getElem?_append_right H,d]
    by_cases h : j-ε.transpose.rowLens.length < f.bot.length
    · rw [List.getElem?_eq_getElem h]
      exact small _ (List.getElem_mem h)
    rw [List.getElem?_eq_none (by omega : f.bot.length ≤ j-ε.transpose.rowLens.length)]
    decide
  obtain ⟨cu,cl⟩ := counts_split counts
  obtain ⟨p,hp⟩ := up.2 V 0 bits cu
  obtain ⟨q,hq⟩ := down.2 V (0+f.upper.length) bits cl
  obtain ⟨high,r,hr⟩ := bottom (D:=64) (by decide) perm bound rfl size (by omega) fit
  have ht := layout_height _ (block_bounded V 0 f.upper.length bits)
  have joined := twisted_layout (k:=2) (h:=a) (L:=2) (U:=f.start)
    cols full (finiteSource_self_conjugate i) he ha bot (by rw [t,two])
    (blockLoad V 0 f.upper.length) (blockLoad V (0+f.upper.length) f.lower.length)
    (slimBottom (w:=w) a b f.extra.sum) (ht.trans_lt tall) high p q r
    (outputBand 64 f.start f.stop) (outputBand 64 f.lo f.hi) (bottomLetters 2 64)
    (by omega) (fun _ h=>h.1) (fun _ h=>h.2.trans hi) (fun _ h=>lo.trans_lt h.1)
    (fun _ h=>h) hp hq hr
  simpa only [ds,List.length_append,block_append] using joined

#print axioms realize
end Frame
end
end KiwiLean.S0047.FiniteCore.Twist
