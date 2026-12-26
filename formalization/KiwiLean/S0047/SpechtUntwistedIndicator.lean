import KiwiLean.S0047.CriticalHookIndicators
import KiwiLean.S0047.ExteriorGelfand
import Mathlib.GroupTheory.Perm.Cycle.Type

/-! The *ordinary*, not sign-weighted, Frobenius–Schur indicator of every original complex Specht is exactly +1, including degree zero. The actual symmetric coordinate pairing and strong reality force the alternating invariant space to be zero. -/
namespace KiwiLean.S0047.CriticalHook
open OAI.Saxl
open scoped TensorProduct
noncomputable section

private theorem alternating_map_of_rank {G V W : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    [Module.Finite ℂ V] [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
    (ρ : Representation ℂ G V) (τ : Representation ℂ G W) (p : Bool) :
    0 < Module.finrank ℂ (Representation.IntertwiningMap τ (signedSquare ρ p).toRepresentation) ↔
    ∃ f : Representation.IntertwiningMap τ (signedSquare ρ p).toRepresentation, f ≠ 0 :=
  Module.finrank_pos_iff_exists_ne_zero (R := ℂ)
    (M := Representation.IntertwiningMap τ (signedSquare ρ p).toRepresentation)

lemma trivial_alternating_rank {n : ℕ} {α : YoungDiagram} (a : Tableau n α) :
    flipRank a false false = 0 := by
  classical
  apply Nat.eq_zero_of_not_pos
  intro hp
  obtain ⟨f,hf⟩ := (alternating_map_of_rank (V:=Specht a) (W:=ℂ)
    (spechtRep a) (testLine n false) false).mp hp
  let _ := specht_irreducible a
  let B := (spechtSelfDual a).toLinearEquiv
  have sym (x y : Specht a) : B x y=B y x := dotProduct_comm x.val y.val
  have mov (g) (x y : Specht a) : B (spechtRep a g x) y=B x (spechtRep a g⁻¹ y) :=
    wordPair_move g x.val y.val
  apply hf
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro z
  apply Subtype.ext
  change (f z).val=0
  apply exterior_fixed_eq_zero (spechtRep a) B sym mov
  · exact Module.End.mem_eigenspace_iff.mp (f z).property
  · intro g
    obtain ⟨s,hs⟩ := isConj_iff.mp (Equiv.Perm.isConj_iff_cycleType_eq.mpr (Equiv.Perm.cycleType_inv g).symm)
    refine ⟨s⁻¹,?_,by simpa only [inv_inv] using hs⟩
    exact (congrArg Subtype.val (LinearMap.congr_fun (f.isIntertwining' s⁻¹) z)).symm

theorem ordinary_indicator_one {n : ℕ} {α : YoungDiagram} (a : Tableau n α) :
    indicator a false = 1 := by
  have zero := trivial_alternating_rank a
  have pos := ordinary_indicator_rank a false
  simp only [zero,Nat.add_zero,Bool.false_eq_true,false_and,ite_false] at pos
  rw [signed_indicator_eq,zero,pos]
  norm_num

#print axioms trivial_alternating_rank
#print axioms ordinary_indicator_one
end
end KiwiLean.S0047.CriticalHook
