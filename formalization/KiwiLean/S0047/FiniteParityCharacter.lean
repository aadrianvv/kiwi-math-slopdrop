import KiwiLean.S0047.FiniteFastCharacter
import KiwiLean.S0047.FiniteSources

/-! A self-conjugate source has zero character at each odd cycle type.
The check at such a class only needs to certify the supplied zero. -/
namespace KiwiLean.S0047
open OAI.Saxl YoungDiagram
noncomputable section

def evenEndpoint (n : ℕ) (u : List ℕ) (c : Multiset ℕ) : ℤ :=
  if (-1:ℤ)^(c.sum+c.card) = -1 then 0 else directEndpoint u (quickFullRows n c)

theorem evenEndpoint_eq {n : ℕ} {α : YoungDiagram} (a : Tableau n α)
    (ha : α.transpose = α) (c : Multiset ℕ) (hc : c ∈ quickClassCatalogue n) :
    evenEndpoint n α.rowLens c = directEndpoint α.rowLens (quickFullRows n c) := by
  rw [quickClassCatalogue_eq] at hc
  let g := cycleRep n c
  have E : g.cycleType = c := cycleRep_realizes hc
  unfold evenEndpoint
  split
  · rename_i h
    have H := char_specht_transpose a g
    rw [specht_char_shape ha (transposeTableau a) a] at H
    have s : signC g = -1 := by
      rw [signC_def,Equiv.Perm.sign_of_cycleType,E]
      simpa using congrArg (fun z : ℤ => (z:ℂ)) h
    rw [s,neg_one_mul] at H
    apply Int.cast_injective (α:=ℂ)
    rw [Int.cast_zero,quickFullRows_eq,←E,fullCycleRows_perm,(directEndpoint_correct n).genuine le_rfl a g]
    linear_combination -H / 2
  · rfl

theorem finite_evenEndpoint (i : Fin 55) (c : Multiset ℕ) (hc : c ∈ quickClassCatalogue (i.val+10)) :
    evenEndpoint (i.val+10) (finiteSource i).rowLens c =
      directEndpoint (finiteSource i).rowLens (quickFullRows (i.val+10) c) :=
  evenEndpoint_eq (canonicalTableau _ (finiteSource_card i)) (finiteSource_self_conjugate i) c hc

#print axioms finite_evenEndpoint
end
end KiwiLean.S0047
