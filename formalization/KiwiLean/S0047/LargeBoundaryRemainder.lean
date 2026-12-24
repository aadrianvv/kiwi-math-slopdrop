import KiwiLean.S0047.TwoRowShapeGeometry
import KiwiLean.S0047.EnlargedStaircase
import Mathlib.Data.List.Nodup
/-! Remove one copy of each row 4,3,2,1 from the literal enlarged staircase.
All remaining equal-length row packet sizes are bounded by half its cardinality. -/
namespace KiwiLean.S0047.Shape
noncomputable section
open OAI.Saxl OAI.Saxl.Columns

def middleRows (k : ℕ) := (List.range k).map (fun i => 5+i)
def remainingRows (m b s : ℕ) := [m+b+s-1,m+b-1] ++ middleRows (m-6) ++
  List.replicate b 2 ++ List.replicate (s-1) 1
def largeRemainder (m b s : ℕ) := (columnShape (remainingRows m b s)).transpose

private lemma middle_large (k j : ℕ) : (middleRows k).countP (fun n => j<n) = k-(j+1-5) := by
  induction k with
  | zero => simp [middleRows]
  | succ k ih =>
    change ((List.range (k+1)).map _).countP _ = _
    rw [List.range_succ,List.map_append,List.countP_append]
    change (middleRows k).countP _ + ([5+k] : List ℕ).countP (fun n => j<n) = _
    rw [ih,List.countP_singleton]; split_ifs <;> simp_all <;> omega

theorem largeRemainder_reconstruct (m b s : ℕ) (hm : 8≤m) (hs : 1≤s) :
    vAdd (staircase 4) (largeRemainder m b s)=enlarged m b s (by omega) hs := by
  apply SetLike.ext; rintro ⟨i,j⟩
  rw [YoungDiagram.mem_iff_lt_colLen,YoungDiagram.mem_iff_lt_colLen,vAdd_col,staircase_colLen,enlarged_colLen]
  rw [largeRemainder,YoungDiagram.colLen_transpose]
  rw [columnShape_rowLen]
  simp only [remainingRows,List.countP_append,middle_large,List.countP_replicate,List.countP_cons,List.countP_nil,zero_add]
  simp only [enlargedHeight,decide_eq_true_eq]
  split_ifs <;> omega

theorem largeRemainder_size (m b s : ℕ) (hm : 8≤m) (hs : 1≤s) :
    10+(largeRemainder m b s).card = (staircase m).card+2*(2*b+s-1) := by
  have E := congrArg YoungDiagram.card (largeRemainder_reconstruct m b s hm hs)
  rw [vAdd_card,enlarged_card] at E
  simpa only [show (staircase 4).card=10 by rw [staircase_card]] using E

private lemma middle_count (k c : ℕ) :
    (middleRows k).count c = if 5≤c ∧ c<5+k then 1 else 0 := by
  classical
  have hn : (middleRows k).Nodup := List.nodup_range.map (show Function.Injective (fun i : ℕ => 5+i) from fun _ _ he => Nat.add_left_cancel he)
  have he : c∈middleRows k ↔ 5≤c ∧ c<5+k := by
    constructor
    · intro hc; obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hc
      have := List.mem_range.mp hi; omega
    · rintro ⟨h₁,h₂⟩; exact List.mem_map.mpr ⟨c-5,List.mem_range.mpr (by omega),by omega⟩
  by_cases h : 5≤c ∧ c<5+k
  · rw [ite_eq_left h]; exact List.count_eq_one_of_mem hn (he.mpr h)
  · rw [ite_eq_right h]; exact List.count_eq_zero.mpr (fun z=>h (he.mp z))

private lemma big_stair (m : ℕ) (hm : 8≤m) : 2*m+10≤(staircase m).card := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
  have H := staircase_card_double (8+k)
  nlinarith

theorem largeRemainder_packet_bound (m b s c : ℕ) (hm : 8≤m) (hs : 1≤s)
    (hc : 0<c) : 2*(c * (remainingRows m b s).count c) ≤ (largeRemainder m b s).card := by
  have H := largeRemainder_size m b s hm hs
  have hb := big_stair m hm
  simp only [remainingRows,List.count_append,middle_count,List.count_replicate,List.count_cons,List.count_nil,
    beq_iff_eq,zero_add]
  split_ifs <;> simp_all only [Nat.mul_zero,Nat.mul_one,zero_add,add_zero] <;> subst_vars <;> omega

#print axioms largeRemainder_reconstruct
#print axioms largeRemainder_packet_bound
end
end KiwiLean.S0047.Shape
