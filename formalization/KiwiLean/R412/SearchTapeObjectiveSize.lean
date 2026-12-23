import KiwiLean.R412.SearchTapeUpdate
import KiwiLean.R412.SearchTapePackBound
import KiwiLean.R412.SearchTapePivot
import KiwiLean.R412.SearchLPTapeDot
import KiwiLean.R412.LPOracle

/-! The dynamic bit allowance of the optimizer is not a size oracle. Work
out ceil(log₂(|num|+den)) by subtracting one on the normalized tapes and
measuring the trimmed result. All row totals are counted with unary marks. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork
open Adaptive
variable {m : ℕ}

theorem trim_exact_size (a : Word) : (trim a).1.length=(value a).size := by
  apply le_antisymm (trim_width a (Nat.size_le.mp le_rfl))
  apply Nat.size_le.mpr
  rw [←(trim_val a).1]
  exact value_small _

private theorem clog_pred (x : ℕ) (p : 0<x) : (x-1).size=Nat.clog 2 x := by
  apply eq_of_forall_ge_iff
  intro t
  rw [Nat.size_le,Nat.clog_le_iff_le_pow (by decide)]; omega

def sizeChunk (a : Fraction) :=
  let v:=pack a; let z:=plus v.1.top.word v.1.bottom
  let d:=subtract z.1 [true]; let t:=trim d.1.1
  let marks:=t.1.map (fun _=>())
  (marks,v.2+z.2+d.2+t.2+3*t.1.length+6)

theorem sizeChunk_size (a : Fraction) :
    (sizeChunk a).1.length=Nat.clog 2 (a.read.num.natAbs+a.read.den) := by
  let v:=pack a; let z:=plus v.1.top.word v.1.bottom
  have E : value z.1=a.read.num.natAbs+a.read.den := (plus_value ..).trans (by rw [(pack_digits a).1,(pack_digits a).2])
  have P : 0<value z.1 := by rw [E]; exact Nat.add_pos_right _ a.read.den_pos
  have N : (subtract z.1 [true]).1.2=false := by
    apply Bool.eq_false_iff.mpr; intro h
    have hh:=(subtract_correct z.1 [true]).1.mp h; change value z.1<1 at hh; omega
  have V:=(subtract_correct z.1 [true]).2 N
  change value (subtract z.1 [true]).1.1=value z.1-1 at V
  change ((trim _).1.map _).length=_
  rw [List.length_map,trim_exact_size,V,clog_pred _ P,E]

def chunkBill (w : ℕ) := invBill w+25*(2*(w+1)+1)+(1+20*(w+3))+(1+5*(w+3))+3*(w+3)+6

theorem sizeChunk_work (w : ℕ) (a : Fraction) (h : a.width≤w) :
    (sizeChunk a).2≤chunkBill w := by
  let v:=pack a; let z:=plus v.1.top.word v.1.bottom; let d:=subtract z.1 [true]; let t:=trim d.1.1
  have p := (pack_window a).trans (Nat.add_le_add_right h 1)
  have tx : v.1.top.word.length≤w+1 := (le_max_left ..).trans p
  have dx : v.1.bottom.length≤w+1 := (le_max_right ..).trans p
  have zp:=plus_size v.1.top.word v.1.bottom
  change z.1.length=max v.1.top.word.length v.1.bottom.length+1 ∧ z.2≤25*(v.1.top.word.length+v.1.bottom.length+1) at zp
  have lo : z.1.length≤w+2 := zp.1.le.trans (Nat.add_le_add_right (max_le tx dx) 1)
  have ds:=ripple_size nextBorrow (max z.1.length 1) z.1 [true] false
  change d.1.1.length=max z.1.length 1 ∧ d.2=1+20*max z.1.length 1 at ds
  have tw : t.1.length≤d.1.1.length := trim_length _
  have tc : t.2=1+5*d.1.1.length := (trim_val _).2
  have vc : v.2≤ invBill w := (pack_work _).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (by omega) _)) 3)
  change v.2+z.2+d.2+t.2+3*t.1.length+6≤_; unfold chunkBill; omega

def countChunks : List Marks→Marks×ℕ
  | []=>([],1)
  | h::l=>let t:=countChunks l; (h++t.1,t.2+2*h.length+3)

theorem chunks_length (l : List Marks) : (countChunks l).1.length=(l.map List.length).sum := by
  induction l with | nil=>rfl | cons a t ih=>simp [countChunks,ih]

theorem chunks_work (l : List Marks) : (countChunks l).2=1+2*(l.map List.length).sum+3*l.length := by
  induction l with | nil=>rfl | cons a t ih=>simp [countChunks,ih]; omega

def objectiveSize (c : TapeRow m) :=
  let z:=gather (fun i=>let t:=c.fetch i; let k:=sizeChunk t.1; (k.1,t.2+k.2+2)) (List.finRange m)
  let t:=countChunks z.1
  (t.1.length,z.2+t.2+t.1.length+(m+1)*(m+2)+5)

theorem objectiveSize_read (c : TapeRow m) : (objectiveSize c).1=ExactLP.inputBits c.point := by
  simp only [objectiveSize,chunks_length,gather_rows,List.map_map,Function.comp_def,sizeChunk_size]
  unfold ExactLP.inputBits
  rw [←List.sum_ofFn]
  simp [List.ofFn_eq_map,TapeRow.point]

def sizeBill (m w : ℕ) := (1+m*(2*m+chunkBill (w+1)+7))+(1+2*(m*(w+1))+3*m)+m*(w+1)+(m+1)*(m+2)+5

theorem objectiveSize_work (c : TapeRow m) (w : ℕ) (oc : c.ok) (hc : ∀j,Short w (c.point j)) :
    (objectiveSize c).2≤sizeBill m w := by
  let f (i : Fin m):=let t:=c.fetch i; let k:=sizeChunk t.1; (k.1,t.2+k.2+2)
  let z:=gather f (List.finRange m); let t:=countChunks z.1
  have gc:=gather_cost f (List.finRange m) (2*m+chunkBill (w+1)+4) (by
    intro i _; have T:=fetch_work c i; have K:=sizeChunk_work (w+1) (c.fetch i).1 ((oc i).2 _ (hc i).within)
    change (c.fetch i).2+_+2≤_; omega)
  rw [List.length_finRange] at gc
  have sz : t.1.length=ExactLP.inputBits c.point := objectiveSize_read c
  have b:=ExactLP.inputBits_le hc
  have H:=chunks_work z.1; rw [←chunks_length,show z.1.length=m by simp [z,gather_rows]] at H
  change t.2=1+2*t.1.length+3*m at H; change z.2≤_ at gc
  rw [show 2*m+chunkBill (w+1)+4+3=2*m+chunkBill (w+1)+7 by omega] at gc
  change z.2+t.2+t.1.length+(m+1)*(m+2)+5≤_; unfold sizeBill; omega

#print axioms sizeChunk_size
#print axioms objectiveSize_read
#print axioms objectiveSize_work
end KiwiLean.R412.BitWork
