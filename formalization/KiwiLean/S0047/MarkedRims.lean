import KiwiLean.S0047.SparseMN
import KiwiLean.S0047.MurnaghanRows
import TauCeti.RepresentationTheory.Symmetric.Specht.Orthogonality

/-! Remove just the marked cycles before averaging the unmarked permutation. The remaining
Specht labels arise only after deleting the specified number of boxes from the actual source. -/
namespace KiwiLean.S0047
open Finset YoungDiagram TauCeti
noncomputable section

def markedCoeff (m : ℕ) (u : List ℕ) : List ℕ → List ℕ → ℤ
  | [],v => if u=v then 1 else 0
  | _::s,v => ∑ w ∈ sparseLower u (m+s.sum), rowRimWeight u w * markedCoeff m w s v

theorem mnRows_peel (u x c : List ℕ) (hu : validRows u (x.sum+c.sum) (x.sum+c.sum)) :
    mnRows u (x++c) = ∑ v ∈ (partitionRows c.sum c.sum).toFinset,
      markedCoeff c.sum u x v * mnRows v c := by
  induction x generalizing u with
  | nil =>
    have he : u ∈ (partitionRows c.sum c.sum).toFinset := List.mem_toFinset.mpr <|
      (mem_partitionRows _ _ _).mpr (by simpa only [List.sum_nil,zero_add] using hu)
    simp [markedCoeff,ite_mul,he]
  | cons k s ih =>
    have hm : validRows u (k+(s++c).sum) (k+(s++c).sum) := by
      simpa only [List.sum_cons,List.sum_append,Nat.add_assoc] using hu
    rw [List.cons_append,mnRows_eq_sparse _ _ _ hm,List.sum_append]
    calc
      _ = ∑ w ∈ sparseLower u (s.sum+c.sum), rowRimWeight u w *
          (∑ v ∈ (partitionRows c.sum c.sum).toFinset, markedCoeff c.sum w s v * mnRows v c) := by
        refine sum_congr rfl fun w hw => ?_
        rw [ih _ ((mem_filter.mp hw).2.1)]
      _ = _ := by
        simp only [markedCoeff,Nat.add_comm c.sum s.sum,Finset.mul_sum,Finset.sum_mul,mul_assoc]
        rw [Finset.sum_comm]

theorem mnRows_marked_char {m : ℕ} (u x : List ℕ) (q : Nat.Partition m)
    (hu : validRows u (x.sum+m) (x.sum+m)) :
    mnRows u (x++(ofPartition q).rowLens) = ∑ p : Nat.Partition m,
      markedCoeff m u x (ofPartition p).rowLens * symmetricCharacterTable m p q := by
  let c := (ofPartition q).rowLens
  have hs : c.sum=m := by simp [c]
  have he := mnRows_peel u x c (by simpa only [hs] using hu)
  rw [hs,List.sum_toFinset _ (partitionRows_nodup _ _),sum_partition_rows] at he
  rw [he]
  refine sum_congr rfl fun p _ => ?_
  rw [show mnRows (ofPartition p).rowLens c = symmetricCharacterTable m p q from by
    rw [show c=q.parts.sort (· ≥ ·) from rowLens_ofPartition_eq_sort_parts q,mnRows_eq_spechtCharValue,symmetricCharacterTable_apply]]

#print axioms mnRows_marked_char
end
end KiwiLean.S0047
