import KiwiLean.S0047.FiniteBlockSkewSupport
import KiwiLean.S0047.SpechtUntwistedIndicator
import KiwiLean.S0047.SpechtRowCharacter
import OAI.RepresentationTheory.Saxl.SpechtClassification
import TauCeti.GroupTheory.Perm.SumCongr

/-! Averaging a genuine Specht character of the square of a block permutation over the large block costs exactly one per surviving large Specht. All large character values and all large Kronecker coefficients disappear. -/
namespace KiwiLean.S0047.BlockSkew
open Finset YoungDiagram TauCeti Equiv Equiv.Perm OAI.Saxl CriticalHook
noncomputable section
open scoped Classical

def whole {d : ℕ} (g : PermN d) := g.partition.parts.sort (· ≥ ·)

lemma whole_parts {d : ℕ} (g : PermN d) : (whole g : Multiset ℕ)=g.partition.parts :=
  Multiset.sort_eq _ _

lemma whole_sum {d : ℕ} (g : PermN d) : (whole g).sum=d := by
  have h:=congrArg Multiset.sum (whole_parts g)
  simpa using h.trans g.partition.parts_sum

lemma row_realizes {n : ℕ} (p : Nat.Partition n) (g : PermN n) (s : List ℕ)
    (parts : g.partition.parts=(s : Multiset ℕ)) :
    mnRows (ofPartition p).rowLens s=spechtChar p g := by
  let q := (partitionEquivConjClasses n).symm (ConjClasses.mk g)
  have eq : q.parts=g.partition.parts := parts_partitionEquivConjClasses_symm_mk n g
  rw [mnRows_eq_spechtCharValue_of_parts s p q (eq.trans parts)]
  exact spechtCharValue_eq_spechtChar p q ((partitionEquivConjClasses n).apply_symm_apply _).symm

private lemma find_row {d : ℕ} (b : List ℕ) (hb : b∈(partitionRows d d).toFinset) :
    ∃p : Nat.Partition d, (ofPartition p).rowLens=b := by
  have h:=(mem_partitionRows _ _ _).mp (List.mem_toFinset.mp hb)
  let p : Nat.Partition d := ⟨b,fun {a} ha=>(h.2.2 a ha).1,by simpa using h.1⟩
  refine ⟨p,?_⟩
  rw [rowLens_ofPartition_eq_sort_parts]
  exact List.mergeSort_eq_self (· ≥ ·) h.2.1.pairwise

theorem square_row_mean {d : ℕ} (b : List ℕ) (hb : b∈(partitionRows d d).toFinset) :
    chiAvg (fun h : PermN d => (mnRows b (whole (h^2)):ℂ))=1 := by
  obtain ⟨p,rfl⟩:=find_row b hb
  rw [←ordinary_indicator_one (partitionTableau p)]
  apply congrArg chiAvg
  funext h
  change (mnRows (ofPartition p).rowLens (whole (h^2)):ℂ)=(spechtRep (partitionTableau p)).character (h^2)*1
  rw [mul_one]
  exact mnRows_eq_OAI_character (partitionTableau p) (h^2)

private lemma actual_valid {n : ℕ} (p : Nat.Partition n) :
    validRows (ofPartition p).rowLens n n :=
  (mem_partitionRows _ _ _).mp (by simpa only [card_ofPartition] using rowLens_in_partitionRows (ofPartition p))

/-- Original S_(k+d) character of the square, collapsed to one small rim sum. -/
theorem block_square_mean {k d : ℕ} (p : Nat.Partition (k+d)) (g : PermN k) :
    chiAvg (fun h : PermN d => (spechtChar p ((finSumPerm g h)^2):ℂ))=
      ∑ b∈frontier d (ofPartition p).rowLens (whole (g^2)),(coeff d (ofPartition p).rowLens (whole (g^2)) b:ℂ) := by
  let u := (ofPartition p).rowLens
  let s := whole (g^2)
  have ssum : s.sum=k := whole_sum _
  have vu : validRows u (s.sum+d) (s.sum+d) := by rw [ssum];exact actual_valid p
  have eq (h : PermN d) : (spechtChar p ((finSumPerm g h)^2):ℂ)=
      ∑ b∈frontier d u s, (coeff d u s b:ℂ)*(mnRows b (whole (h^2)):ℂ) := by
    have H:=(row_realizes p ((finSumPerm g h)^2) (s++whole (h^2)) (by
      rw [finSumPerm_pow,parts_partition_finSumPerm,←Multiset.coe_add]
      change _=(whole (g^2):Multiset ℕ)+(whole (h^2):Multiset ℕ)
      rw [whole_parts,whole_parts]))
    have valid : validRows u (s.sum+(whole (h^2)).sum) (s.sum+(whole (h^2)).sum) := by
      rw [show (whole (h^2)).sum=d from whole_sum _];exact vu
    rw [←H,mn_append_frontier u s _ valid,show (whole (h^2)).sum=d from whole_sum _]
    simp only [Int.cast_sum,Int.cast_mul,u]
  calc
    _ = ∑ b∈frontier d u s,(coeff d u s b:ℂ)*chiAvg (fun h : PermN d=> (mnRows b (whole (h^2)):ℂ)) := by
      unfold chiAvg
      simp_rw [eq]
      rw [Finset.sum_comm,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      rw [←Finset.mul_sum]
      ring
    _ = _ := by
      apply Finset.sum_congr rfl
      intro b hb
      rw [square_row_mean b (frontier_subset u s vu hb),mul_one]

#print axioms square_row_mean
#print axioms block_square_mean
end
end KiwiLean.S0047.BlockSkew
