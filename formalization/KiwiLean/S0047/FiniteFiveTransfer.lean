import KiwiLean.S0047.FinitePacketCone
import KiwiLean.S0047.FiniteFourTransfer

/-! The general packet test at height five, expressed by four gaps,
the smallest row, and four initial row sums. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset

def five (a b c d e : ℕ) := hAdd (four (a-e) (b-e) (c-e) (d-e)) (rect 5 e)

theorem five_row {a b c d e : ℕ} (h : b ≤ a) (k : c ≤ b) (l : d ≤ c) (m : e ≤ d) (i : ℕ) :
    (five a b c d e).rowLen i =
      if i=0 then a else if i=1 then b else if i=2 then c else if i=3 then d else if i=4 then e else 0 := by
  rw [five,hAdd_row,rect_row,four_row (by omega : b-e ≤ a-e) (by omega) (by omega)]
  split_ifs <;> omega

theorem five_height (a b c d e : ℕ) : (five a b c d e).colLen 0 ≤ 5 := by
  by_contra! h
  have H := mem_iff_lt_rowLen.mp (show (5,0) ∈ five a b c d e from mem_iff_lt_colLen.mpr h)
  simp [five,four,three,hAdd_row,rect_row] at H

theorem five_rows {a b c d e : ℕ} (h : b ≤ a) (k : c ≤ b) (l : d ≤ c) (m : e ≤ d) (p : 0 < e) :
    (five a b c d e).rowLens = [a,b,c,d,e] := by
  have E : (five a b c d e).colLen 0 = 5 := by
    refine le_antisymm (five_height ..) ?_
    exact mem_iff_lt_colLen.mp (show (4,0) ∈ five a b c d e from mem_iff_lt_rowLen.mpr
      (by simpa [five_row h k l m] using p))
  unfold rowLens
  rw [E,show List.range 5 = [0,1,2,3,4] by decide]
  simp [five_row h k l m]

def FiveData (i : Fin 55) (s w : List ℕ) (j k l m p q r u : ℕ) :=
  PacketData i s w ∧ packetBound w 1 j = p ∧ packetBound w 2 k = q ∧
    packetBound w 3 l = r ∧ packetBound w 4 m = u

instance (i : Fin 55) (s w : List ℕ) (j k l m p q r u : ℕ) :
    Decidable (FiveData i s w j k l m p q r u) := by unfold FiveData;infer_instance

set_option maxHeartbeats 0 in
attribute [local irreducible] finiteSource finiteSourceRows signedMultiplicity in
theorem five_transfer {i : Fin 55} {s w : List ℕ} {a b c d e j k l m p q r u : ℕ}
    (seed : Both (rowsShape s) (five a b c d e))
    (ord : b ≤ a ∧ c ≤ b ∧ d ≤ c ∧ e ≤ d)
    (data : FiveData i s w j k l m p q r u)
    {μ : YoungDiagram} (t : Tableau (i.val+10) μ) (height : μ.colLen 0 = 5)
    (gaps : μ.rowLen 1+a ≤ μ.rowLen 0+b ∧ μ.rowLen 2+b ≤ μ.rowLen 1+c ∧
      μ.rowLen 3+c ≤ μ.rowLen 2+d ∧ μ.rowLen 4+d ≤ μ.rowLen 3+e ∧ e ≤ μ.rowLen 4)
    (sums : p+a ≤ μ.rowLen 0 ∧ q+a+b ≤ μ.rowLen 0+μ.rowLen 1 ∧
      r+a+b+c ≤ μ.rowLen 0+μ.rowLen 1+μ.rowLen 2 ∧
      u+a+b+c+d ≤ μ.rowLen 0+μ.rowLen 1+μ.rowLen 2+μ.rowLen 3) :
    Both (finiteSource i) μ := by
  obtain ⟨O,A,B,C⟩ := ord
  obtain ⟨data,P,Q,R,U⟩ := data
  apply packet_transfer seed data t
  · intro x hx
    have H := hx.trans_le (five_height ..)
    have V : μ.rowLen 5 = 0 := rowLen_zero_of_height_le μ height.le
    interval_cases x <;> simp [five_row O A B C] <;> omega
  · intro x hx hx'
    rw [height] at hx'
    interval_cases x
    · exact ⟨j,by simp [rowPrefix,five_row O A B C,P];omega⟩
    · exact ⟨k,by simp [rowPrefix,sum_range_succ,five_row O A B C,Q];omega⟩
    · exact ⟨l,by simp [rowPrefix,sum_range_succ,five_row O A B C,R];omega⟩
    · exact ⟨m,by simp [rowPrefix,sum_range_succ,five_row O A B C,U];omega⟩

#print axioms five_transfer
end
end KiwiLean.S0047.FiniteCore
