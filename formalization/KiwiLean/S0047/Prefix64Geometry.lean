import KiwiLean.S0047.Staged64Numerics
import KiwiLean.S0047.HookRepresentation
import KiwiLean.S0047.PaddedClass
import KiwiLean.S0047.SpechtRowCharacter
import KiwiLean.S0047.FiniteSources

/-! No target table or nonidentity target character is used in this degree-64 theorem.
Every actual Specht exceeding the indicated dimension threshold has a positive signed rank. -/
namespace KiwiLean.S0047
open OAI.Saxl YoungDiagram
noncomputable section

theorem finiteSource_top_rows : (finiteSource 54).rowLens = prefix64Rows := by
  change (ofRowLens (finiteSourceRows 54) _).rowLens = prefix64Rows
  rw [rowLens_ofRowLens_eq_self (by decide : ∀ x ∈ finiteSourceRows 54, 0 < x)]
  rfl

private def classValue64 (μ : YoungDiagram) (u : Multiset ℕ) : ℤ :=
  mnRows μ.rowLens (fullCycleRows 64 u)

private theorem classValue64_char {μ : YoungDiagram} (t : Tableau 64 μ) (g : Equiv.Perm (Fin 64)) :
    (classValue64 μ g.cycleType:ℂ) = (spechtRep t).character g := by
  simpa only [classValue64,fullCycleRows_perm] using mnRows_eq_OAI_character t g

private theorem classValue64_id {μ : YoungDiagram} (t : Tableau 64 μ) :
    classValue64 μ 0 = (Module.finrank ℂ (Specht t):ℤ) := by
  apply Int.cast_injective (α:=ℂ)
  simpa only [Equiv.Perm.cycleType_one,Representation.char_one,Int.cast_natCast] using classValue64_char t 1

abbrev Verified64Source : Prop := ∀ u ∈ movedCut 64 8,
  mnWithIdentity hookRowDimension prefix64Rows (insertionDesc u) = prefix64Value u

private theorem classValue64_prefix (cert : Verified64Source) {u : Multiset ℕ} (h : u ∈ movedCut 64 8) :
    classValue64 (finiteSource 54) u = prefix64Value u := by
  have hr : validRows prefix64Rows prefix64Rows.sum prefix64Rows.sum := by decide
  have hs : prefix64Rows.sum = 64 := by decide
  have he : ((insertionDesc u):Multiset ℕ) = u := by simp [insertionDesc_eq]
  have hc : (insertionDesc u).sum ≤ prefix64Rows.sum := by
    have hu := ((mem_movedCut _).mp h).2
    have eqs := congrArg Multiset.sum he
    simp only [Multiset.sum_coe] at eqs
    omega
  rw [classValue64,finiteSource_top_rows,fullCycleRows_eq_padded _ ((mem_movedCut _).mp h).1,
    ←hs,←reduced_mn_genuine _ _ hr hc]
  exact cert _ h

theorem signed_above_dimension_of_verified64 (cert : Verified64Source) (a : Tableau 64 (finiteSource 54))
    {μ : YoungDiagram} (t : Tableau 64 μ) (p : Bool)
    (ht : staged64Floor p ≤ (Module.finrank ℂ (Specht t):ℤ)) :
    0 < signedMultiplicity a t p := by
  obtain ⟨hu,hp,hd,hgap⟩ := staged64_constants p
  apply signedMultiplicity_of_staged_floor a t p 8 10
    (classValue64 _) (classValue64 _) prefix64Value (classValue64_char a) (classValue64_char t)
    (fun _ hu => classValue64_prefix cert hu) (staged64Energy p) (staged64Floor p)
    (staged64_energy _) hu hp hd _ hgap
  simpa only [classValue64_id t] using ht

theorem source_itself_in_both_of_verified64 (cert : Verified64Source) (a t : Tableau 64 (finiteSource 54)) :
    0 < signedMultiplicity a t true ∧ 0 < signedMultiplicity a t false := by
  have he : (0 : Multiset ℕ) ∈ movedCut 64 8 := by simp [mem_movedCut,mem_reducedCycleTypes_iff]
  have h := (classValue64_id t).symm.trans (classValue64_prefix cert he)
  constructor <;> apply signed_above_dimension_of_verified64 cert <;> rw [h] <;> decide

#print axioms signed_above_dimension_of_verified64
#print axioms source_itself_in_both_of_verified64
end
end KiwiLean.S0047
