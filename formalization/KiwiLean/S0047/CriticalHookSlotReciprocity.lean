import KiwiLean.S0047.CriticalHookSlotTrace
import KiwiLean.S0047.CriticalHookFixedAverage

/-! Exact Frobenius reciprocity for the actual skew Specht modules of one
isolated retained corner, with no branching or character decomposition input. -/
namespace KiwiLean.S0047.CriticalHook
open OAI.Saxl Finset
noncomputable section
open scoped Classical

def firstFix (r:ℕ) : Equiv.Perm (Fin r) →* Equiv.Perm (Fin (r+1)) where
  toFun:=liftZero
  map_one' := by
    ext x;exact Fin.cases (by simp) (fun i=>by simp) x
  map_mul' a b:=by
    ext x;exact Fin.cases (by simp) (fun i=>by simp) x

lemma symmetric_char_inv {r:ℕ} {V:Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (ρ:Representation ℂ (Equiv.Perm (Fin r)) V) (g:Equiv.Perm (Fin r)) :
    ρ.character g⁻¹=ρ.character g := by
  obtain ⟨k,e⟩:=isConj_iff.mp (Equiv.Perm.isConj_of_cycleType_eq (Equiv.Perm.cycleType_inv g)).symm
  rw [←e,Representation.char_conj]

section
variable {r:ℕ} {θ μ ν:YoungDiagram} (t:SkewTableau r θ μ)
  (s:SkewTableau (r+1) θ ν) (tail:∀j,(s j.succ).val=(t j).val)
  (row:∀j,(s j).val.1=(s 0).val.1 → j=0) (col:∀j,(s j).val.2=(s 0).val.2 → j=0)

include tail row col in
theorem isolated_frobenius {W:Type*} [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
    (σ:Representation ℂ (Equiv.Perm (Fin (r+1))) W) :
    Module.finrank ℂ (Representation.IntertwiningMap (skewSpecht s).toRepresentation σ)=
      Module.finrank ℂ (Representation.IntertwiningMap (skewSpecht t).toRepresentation (σ.comp (firstFix r))) := by
  let : Invertible (Nat.card (Equiv.Perm (Fin r)):ℂ):=invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let : Invertible (Nat.card (Equiv.Perm (Fin (r+1))):ℂ):=invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have E := normalized_fixed_slot_sum (r:=r) σ.character
    (fun j g=>by simpa only [hop_inv] using Representation.char_conj σ g (hop j))
    (skewSpecht t).toRepresentation.character
  have P : (Module.finrank ℂ (Representation.IntertwiningMap (skewSpecht s).toRepresentation σ):ℂ)=
     (Module.finrank ℂ (Representation.IntertwiningMap (skewSpecht t).toRepresentation (σ.comp (firstFix r))):ℂ) := by
    rw [←Representation.card_inv_mul_sum_char_mul_char_eq_finrank,←Representation.card_inv_mul_sum_char_mul_char_eq_finrank]
    simp only [Nat.card_perm,Nat.card_fin,symmetric_char_inv]
    simp_rw [isolated_skew_character t s tail row col]
    convert E using 2 <;> apply Finset.sum_congr rfl <;> intro i hi <;> exact mul_comm _ _
  exact_mod_cast P
end

#print axioms isolated_frobenius
end
end KiwiLean.S0047.CriticalHook
