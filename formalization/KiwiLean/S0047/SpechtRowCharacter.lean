import KiwiLean.S0047.SpechtPolytabloidTransport
import KiwiLean.S0047.ScalarComparison
import KiwiLean.S0047.MurnaghanRows
import OAI.RepresentationTheory.Saxl.SpechtSubmodule
import TauCeti.RepresentationTheory.Symmetric.Specht.Complex

/-! The integer rim-hook evaluator computes the characters of the literal OAI complex
polytabloid submodules, not only an abstract isomorphic family. -/
namespace KiwiLean.S0047
open OAI.Saxl TauCeti YoungDiagram
noncomputable section

private theorem compare_cast_character {n : ℕ} (μ : YoungDiagram) (he : μ.card = n)
    (t : Tableau n μ)
    (hi : (Representation.baseChange ℂ ((spechtSubrepresentation (R:=ℚ) μ).toRepresentation.comp
      (finCongr he.symm).permCongrHom.toMonoidHom)).IsIrreducible) :
    (Representation.baseChange ℂ ((spechtSubrepresentation (R:=ℚ) μ).toRepresentation.comp
      (finCongr he.symm).permCongrHom.toMonoidHom)).character = (spechtRep t).character := by
  subst n
  have hid : (finCongr (Eq.refl μ.card)).permCongrHom.toMonoidHom =
      MonoidHom.id (Equiv.Perm (Fin μ.card)) := by ext g i; rfl
  simp only [hid,MonoidHom.comp_id] at hi ⊢
  let _ := specht_irreducible t
  exact scalarExtension_char_eq _ _ (rationalSpechtToWords t) (rationalSpechtToWords_equivariant t)
    (rationalSpechtToWords_nonzero t)

theorem spechtChar_eq_word_character {n : ℕ} (p : Nat.Partition n)
    (t : Tableau n (ofPartition p)) (g : Equiv.Perm (Fin n)) :
    (spechtChar p g : ℂ) = (spechtRep t).character g := by
  rw [←character_spechtModuleℂ_intCast]
  exact congrFun (compare_cast_character (ofPartition p) (card_ofPartition p) t
    (FDRep.isIrreducible_of_simple (spechtModuleℂ p))) g

theorem mnRows_eq_OAI_character {n : ℕ} {μ : YoungDiagram}
    (t : Tableau n μ) (g : Equiv.Perm (Fin n)) :
    (mnRows μ.rowLens (g.partition.parts.sort (· ≥ ·)) : ℂ) = (spechtRep t).character g := by
  have hμ : μ.card = n := by simpa using (Fintype.card_congr t).symm
  let p := μ.toPartition hμ
  have aux (η : YoungDiagram) (he : ofPartition p = η) (v : Tableau n η) :
      (mnRows η.rowLens (g.partition.parts.sort (· ≥ ·)) : ℂ) = (spechtRep v).character g := by
    subst η
    let q := (partitionEquivConjClasses n).symm (ConjClasses.mk g)
    have hq : q.parts = g.partition.parts := parts_partitionEquivConjClasses_symm_mk n g
    rw [← hq, mnRows_eq_spechtCharValue]
    have hg : ConjClasses.mk g = (partitionEquivConjClasses n) q :=
      ((partitionEquivConjClasses n).apply_symm_apply (ConjClasses.mk g)).symm
    rw [spechtCharValue_eq_spechtChar p q hg]
    exact spechtChar_eq_word_character p v g
  exact aux μ (ofPartition_toPartition hμ) t

#print axioms mnRows_eq_OAI_character
end
end KiwiLean.S0047
