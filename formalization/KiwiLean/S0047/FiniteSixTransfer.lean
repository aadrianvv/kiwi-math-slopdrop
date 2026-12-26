import KiwiLean.S0047.FinitePacketCone
import KiwiLean.S0047.FiniteFiveTransfer

/-! The general packet test at height six, expressed by five gaps,
the smallest row, and five initial row sums. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset

def six (a b c d e f : ℕ) := hAdd (five (a-f) (b-f) (c-f) (d-f) (e-f)) (rect 6 f)

theorem six_row {a b c d e f : ℕ} (h : b ≤ a) (k : c ≤ b) (l : d ≤ c) (m : e ≤ d) (n : f ≤ e) (i : ℕ) :
    (six a b c d e f).rowLen i =
      if i=0 then a else if i=1 then b else if i=2 then c else if i=3 then d else if i=4 then e else if i=5 then f else 0 := by
  rw [six,hAdd_row,rect_row,five_row (by omega : b-f ≤ a-f) (by omega) (by omega) (by omega)]
  split_ifs <;> omega

theorem six_height (a b c d e f : ℕ) : (six a b c d e f).colLen 0 ≤ 6 := by
  by_contra! h
  have H := mem_iff_lt_rowLen.mp (show (6,0) ∈ six a b c d e f from mem_iff_lt_colLen.mpr h)
  simp [six,five,four,three,hAdd_row,rect_row] at H

theorem six_rows {a b c d e f : ℕ} (h : b ≤ a) (k : c ≤ b) (l : d ≤ c) (m : e ≤ d) (n : f ≤ e) (p : 0 < f) :
    (six a b c d e f).rowLens = [a,b,c,d,e,f] := by
  have E : (six a b c d e f).colLen 0 = 6 := by
    refine le_antisymm (six_height ..) ?_
    exact mem_iff_lt_colLen.mp (show (5,0) ∈ six a b c d e f from mem_iff_lt_rowLen.mpr
      (by simpa [six_row h k l m n] using p))
  unfold rowLens
  rw [E,show List.range 6 = [0,1,2,3,4,5] by decide]
  simp [six_row h k l m n]

def SixData (i : Fin 55) (s w : List ℕ) (j k l m n p q r u v : ℕ) :=
  PacketData i s w ∧ packetBound w 1 j = p ∧ packetBound w 2 k = q ∧
    packetBound w 3 l = r ∧ packetBound w 4 m = u ∧ packetBound w 5 n = v

instance (i : Fin 55) (s w : List ℕ) (j k l m n p q r u v : ℕ) :
    Decidable (SixData i s w j k l m n p q r u v) := by unfold SixData;infer_instance

set_option maxHeartbeats 0 in
attribute [local irreducible] finiteSource finiteSourceRows signedMultiplicity in
theorem six_transfer {i : Fin 55} {s w : List ℕ} {a b c d e f j k l m n p q r u v : ℕ}
    (seed : Both (rowsShape s) (six a b c d e f))
    (ord : b ≤ a ∧ c ≤ b ∧ d ≤ c ∧ e ≤ d ∧ f ≤ e)
    (data : SixData i s w j k l m n p q r u v)
    {μ : YoungDiagram} (t : Tableau (i.val+10) μ) (height : μ.colLen 0 = 6)
    (gaps : μ.rowLen 1+a ≤ μ.rowLen 0+b ∧ μ.rowLen 2+b ≤ μ.rowLen 1+c ∧
      μ.rowLen 3+c ≤ μ.rowLen 2+d ∧ μ.rowLen 4+d ≤ μ.rowLen 3+e ∧ μ.rowLen 5+e ≤ μ.rowLen 4+f ∧ f ≤ μ.rowLen 5)
    (sums : p+a ≤ μ.rowLen 0 ∧ q+a+b ≤ μ.rowLen 0+μ.rowLen 1 ∧
      r+a+b+c ≤ μ.rowLen 0+μ.rowLen 1+μ.rowLen 2 ∧
      u+a+b+c+d ≤ μ.rowLen 0+μ.rowLen 1+μ.rowLen 2+μ.rowLen 3 ∧
      v+a+b+c+d+e ≤ μ.rowLen 0+μ.rowLen 1+μ.rowLen 2+μ.rowLen 3+μ.rowLen 4) :
    Both (finiteSource i) μ := by
  obtain ⟨O,A,B,C,D⟩ := ord
  obtain ⟨data,P,Q,R,U,V⟩ := data
  apply packet_transfer seed data t
  · intro x hx
    have H := hx.trans_le (six_height ..)
    have Z : μ.rowLen 6 = 0 := rowLen_zero_of_height_le μ height.le
    interval_cases x <;> simp [six_row O A B C D] <;> omega
  · intro x hx hx'
    rw [height] at hx'
    interval_cases x
    · exact ⟨j,by simp [rowPrefix,six_row O A B C D,P];omega⟩
    · exact ⟨k,by simp [rowPrefix,sum_range_succ,six_row O A B C D,Q];omega⟩
    · exact ⟨l,by simp [rowPrefix,sum_range_succ,six_row O A B C D,R];omega⟩
    · exact ⟨m,by simp [rowPrefix,sum_range_succ,six_row O A B C D,U];omega⟩
    · exact ⟨n,by simp [rowPrefix,sum_range_succ,six_row O A B C D,V];omega⟩

#print axioms six_transfer
end
end KiwiLean.S0047.FiniteCore
