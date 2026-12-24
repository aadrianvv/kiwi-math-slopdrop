import KiwiLean.S0047.FlipCharacter
import OAI.RepresentationTheory.Saxl.Basic

/-! Split Kronecker multiplicities in the literal complex Specht modules of the
Apache-licensed OpenAI Saxl development. Positive is symmetric and negative alternating. -/
namespace KiwiLean.S0047
noncomputable section
open OAI.Saxl
open scoped TensorProduct

private theorem rank_pos {G V W : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    [Module.Finite ℂ V] [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
    (ρ : Representation ℂ G V) (τ : Representation ℂ G W) (p : Bool) :
    0 < Module.finrank ℂ (Representation.IntertwiningMap τ (signedSquare ρ p).toRepresentation) ↔
    ∃ f : Representation.IntertwiningMap τ (signedSquare ρ p).toRepresentation, f ≠ 0 :=
  Module.finrank_pos_iff_exists_ne_zero (R := ℂ) (M := Representation.IntertwiningMap τ (signedSquare ρ p).toRepresentation)

private theorem rank_sum {G V W : Type*} [Group G] [Fintype G] [AddCommGroup V] [Module ℂ V]
    [Module.Finite ℂ V] [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
    (ρ : Representation ℂ G V) (τ : Representation ℂ G W) :
    Module.finrank ℂ (Representation.IntertwiningMap τ (signedSquare ρ true).toRepresentation) +
    Module.finrank ℂ (Representation.IntertwiningMap τ (signedSquare ρ false).toRepresentation) =
    Module.finrank ℂ (Representation.IntertwiningMap τ (ρ.tprod ρ)) := by
  let : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  apply Nat.cast_injective (R := ℂ)
  rw [Nat.cast_add,signedSquare_intertwining_rank,signedSquare_intertwining_rank,
    ← Representation.card_inv_mul_sum_char_mul_char_eq_finrank τ (ρ.tprod ρ)]
  simp only [flipSign, ite_true, Bool.false_eq_true, ite_false, one_mul, neg_one_mul]
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  simp only [Representation.char_tensor, Pi.mul_apply]
  ring

/-- The multiplicity of the target Specht in the actual flip eigensubrepresentation. -/
def signedMultiplicity {n : ℕ} {α μ : YoungDiagram} (a : Tableau n α) (t : Tableau n μ)
    (positive : Bool) : ℕ :=
  Module.finrank ℂ (Representation.IntertwiningMap (spechtRep t)
    (signedSquare (spechtRep a) positive).toRepresentation)

theorem signedMultiplicity_pos_iff {n : ℕ} {α μ : YoungDiagram}
    (a : Tableau n α) (t : Tableau n μ) (positive : Bool) :
    0 < signedMultiplicity a t positive ↔
    ∃ f : Representation.IntertwiningMap (spechtRep t)
      (signedSquare (spechtRep a) positive).toRepresentation, f ≠ 0 :=
  rank_pos (V := Specht a) (W := Specht t) (spechtRep a) (spechtRep t) positive

/-- Symmetric plus exterior multiplicity equals the ordinary Kronecker coefficient,
not just the dimension of an abstract square. -/
theorem signedMultiplicity_sum {n : ℕ} {α μ : YoungDiagram} (a : Tableau n α) (t : Tableau n μ) :
    signedMultiplicity a t true + signedMultiplicity a t false = kronecker a a t :=
  rank_sum (V := Specht a) (W := Specht t) (spechtRep a) (spechtRep t)

#print axioms signedMultiplicity_pos_iff
#print axioms signedMultiplicity_sum
end
end KiwiLean.S0047
