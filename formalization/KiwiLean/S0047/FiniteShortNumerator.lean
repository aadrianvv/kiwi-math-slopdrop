import KiwiLean.S0047.FiniteFastCharacter
import KiwiLean.S0047.FiniteClassListEnergy

/-! A class sum for smaller packets. The row list is duplicate-free,
and transposition reduces the height used by the endpoint recursion. -/
namespace KiwiLean.S0047
open OAI.Saxl Finset
noncomputable section

def shorterEndpoint (v c : List ℕ) :=
  if readRow v 0 < v.length then
    (-1:ℤ)^((rowCutType c).sum+(rowCutType c).card) * directEndpoint (turnedRows v) c
  else directEndpoint v c

lemma shorter_genuine {n : ℕ} {μ : YoungDiagram} (t : Tableau n μ) (g : Equiv.Perm (Fin n)) :
    (shorterEndpoint μ.rowLens (g.partition.parts.sort (· ≥ ·)) : ℂ) =
    (spechtRep t).character g := by
  have E := shortTarget_genuine t le_rfl directEndpoint (directEndpoint_correct n) g
  have C : rowCutType (g.partition.parts.sort (· ≥ ·)) = g.cycleType := by
    rw [rowCutType,Multiset.sort_eq]
    exact Equiv.Perm.filter_parts_partition_eq_cycleType
  unfold shorterEndpoint
  rw [C]
  unfold shortTarget at E
  rwa [quickFullRows_eq,fullCycleRows_perm] at E

def shortNumerator (n : ℕ) (u v : List ℕ) (p : Bool) :=
  ((quickPartitionRows n n).map (fun c =>
    let z := rowCutType c
    let x := shorterEndpoint u c
    let y := shorterEndpoint u (quickFullRows n (z.bind (reducedPowerPiece 2)))
    (classSize n z:ℤ) * (x^2 + (if p then 1 else -1)*y) * shorterEndpoint v c)).sum

lemma short_numerator_eq (n : ℕ) (u v : List ℕ) (p : Bool) :
    shortNumerator n u v p = rowNumerator n shorterEndpoint u v p := by
  rw [←quickRowNumerator_eq]
  unfold shortNumerator quickRowNumerator correlation
  rw [List.sum_toFinset _ (quickCut_nodup n),List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro c hc
  rw [quickPartitionRows_eq] at hc
  have E := quickFullRows_cut n c ((mem_partitionRows _ _ _).mp hc)
  simp only [Function.comp_apply,twiceSignedRow,E]

#print axioms shorter_genuine
#print axioms short_numerator_eq
end
end KiwiLean.S0047
