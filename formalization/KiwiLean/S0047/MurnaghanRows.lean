import KiwiLean.S0047.RimGeometry
import KiwiLean.S0047.PartitionSums
import TauCeti.RepresentationTheory.Symmetric.Specht.MurnaghanNakayama

/-! The finite row recurrence computes the genuine integer Specht character for every partition,
not merely for the 55 specified witness shapes. -/
namespace KiwiLean.S0047
open Finset YoungDiagram TauCeti
noncomputable section

private theorem empty_character (p q : Nat.Partition 0) : spechtCharValue p q = 1 := by
  obtain ⟨g,hg⟩ := ConjClasses.mk_surjective (partitionEquivConjClasses 0 q)
  rw [spechtCharValue_eq_spechtChar p q hg]
  have hi := FDRep.isIrreducible_of_simple (spechtModuleℂ p)
  let : IsMulCommutative (Equiv.Perm (Fin 0)) := ⟨⟨fun _ _ => Subsingleton.elim _ _⟩⟩
  apply Int.cast_injective (α := ℂ)
  rw [← character_spechtModuleℂ_intCast, Subsingleton.elim g 1, Int.cast_one]
  change Representation.character (spechtModuleℂ p).ρ 1 = 1
  rw [Representation.char_one,
    Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative (spechtModuleℂ p).ρ]
  norm_num

theorem mnRows_eq_spechtCharValue_of_parts (c : List ℕ) {n : ℕ} (p q : Nat.Partition n)
    (hq : q.parts = (c : Multiset ℕ)) :
    mnRows (ofPartition p).rowLens c = spechtCharValue p q := by
  classical
  induction c generalizing n with
  | nil =>
    have hn : n = 0 := by simpa only [hq,Multiset.coe_nil,Multiset.sum_zero] using q.parts_sum.symm
    subst n
    have hr := rowLens_in_partitionRows (ofPartition p)
    simp only [card_ofPartition, partitionRows, List.mem_singleton] at hr
    simp [mnRows,hr,empty_character]
  | cons k c ih =>
    let q0 : Nat.Partition c.sum := ⟨c, fun {a} ha =>
      q.parts_pos (by rw [hq]; exact List.mem_cons_of_mem k ha), by simp⟩
    have hd : q.parts = k ::ₘ q0.parts := hq
    rw [spechtCharValue_eq_sum_rimHook p q q0 hd, mnRows, sum_partition_rows, Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [rowRimWeight_rowLens, ih s q0 rfl]
    split_ifs <;> simp_all

theorem mnRows_eq_spechtCharValue {n : ℕ} (p q : Nat.Partition n) :
    mnRows (ofPartition p).rowLens (q.parts.sort (· ≥ ·)) = spechtCharValue p q :=
  mnRows_eq_spechtCharValue_of_parts _ p q (Multiset.sort_eq _ _).symm

#print axioms mnRows_eq_spechtCharValue
end
end KiwiLean.S0047
