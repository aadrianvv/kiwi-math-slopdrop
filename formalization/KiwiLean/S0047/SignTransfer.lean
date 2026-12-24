import OAI.RepresentationTheory.Saxl.SignEquivalence
import OAI.RepresentationTheory.Saxl.TableauTransport
import KiwiLean.S0047.SignedSpecht

/-! The sign twist of an actual self-conjugate Specht representation fixes ordinary square
multiplicities under transposing the target.  In particular the universal clause is not
inferred merely from the existence (with a possibly different source) of an ordinary universal square. -/
namespace KiwiLean.S0047
noncomputable section
open OAI.Saxl
open scoped TensorProduct

private def equivOfSubEq {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ G V} (S T : Subrepresentation ρ) (h : S = T) :
    S.toRepresentation.Equiv T.toRepresentation := by
  subst T; exact Representation.Equiv.refl _

lemma specht_char_shape {n : ℕ} {α β : YoungDiagram} (h : α = β) (a : Tableau n α) (b : Tableau n β) :
    (spechtRep a).character = (spechtRep b).character := by
  subst β
  exact Representation.char_iso (equivOfSubEq _ _ (spechtSub_tableau_independent a b))

private lemma char_twisted {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (ρ : Representation ℂ (Equiv.Perm (Fin n)) V) (g : Equiv.Perm (Fin n)) :
    (signTwist ρ).character g = signC g * ρ.character g := by
  change LinearMap.trace ℂ V (signC g • ρ g) = _
  simp [Representation.character]

lemma char_specht_transpose {n : ℕ} {μ : YoungDiagram} (t : Tableau n μ) (g : Equiv.Perm (Fin n)) :
    (spechtRep t).character g = signC g * (spechtRep (transposeTableau t)).character g := by
  obtain ⟨e⟩ := specht_sign_transpose t
  exact (congrFun (Representation.char_iso e) g).trans (char_twisted _ _)

private lemma rank_by_character {G V W : Type*} [Group G] [Fintype G] [AddCommGroup V] [Module ℂ V]
    [Module.Finite ℂ V] [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
    (ρ : Representation ℂ G V) (τ : Representation ℂ G W) :
    (Module.finrank ℂ (Representation.IntertwiningMap τ (ρ.tprod ρ)) : ℂ) =
      (Nat.card G : ℂ)⁻¹ * ∑ g : G, (ρ.character g)^2 * τ.character g⁻¹ := by
  let : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  simpa only [Representation.char_tensor, Pi.mul_apply, pow_two] using
    (Representation.card_inv_mul_sum_char_mul_char_eq_finrank τ (ρ.tprod ρ)).symm

lemma kronecker_square_character {n : ℕ} {α μ : YoungDiagram} (a : Tableau n α) (t : Tableau n μ) :
    (kronecker a a t : ℂ) = (Nat.card (Equiv.Perm (Fin n)) : ℂ)⁻¹ * ∑ g : Equiv.Perm (Fin n),
      ((spechtRep a).character g)^2 * (spechtRep t).character g⁻¹ :=
  rank_by_character (V := Specht a) (W := Specht t) (spechtRep a) (spechtRep t)

/-- Self-conjugacy is used on the same source, not via a second universal square. -/
theorem self_conjugate_square_transpose {n : ℕ} {α μ : YoungDiagram} (a : Tableau n α)
    (ha : α.transpose = α) (t : Tableau n μ) : kronecker a a t = kronecker a a (transposeTableau t) := by
  apply Nat.cast_injective (R := ℂ)
  rw [kronecker_square_character, kronecker_square_character]
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  have hs : (spechtRep a).character g = signC g * (spechtRep a).character g := by
    exact (char_specht_transpose a g).trans (congrArg (fun z : ℂ => signC g * z)
      (congrFun (specht_char_shape ha (transposeTableau a) a) g))
  have hw := char_specht_transpose t g⁻¹
  rw [signC_inv] at hw
  rw [hw]
  calc _ = ((signC g * (spechtRep a).character g) * (spechtRep a).character g) *
      (spechtRep (transposeTableau t)).character g⁻¹ := by ring
       _ = _ := by rw [← hs]; ring

#print axioms self_conjugate_square_transpose
end
end KiwiLean.S0047
