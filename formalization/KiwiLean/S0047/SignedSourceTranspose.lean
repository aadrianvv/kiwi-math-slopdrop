import KiwiLean.S0047.SignTransfer
/-! Transposing the source of a Specht square preserves each physical flip
multiplicity separately. This is stronger than ordinary target transposition:
the source character is sign-twisted and sign is always +1 on a square. -/
namespace KiwiLean.S0047
noncomputable section
open OAI.Saxl

private lemma rank_formula {n : ℕ} {α μ : YoungDiagram} (a : Tableau n α) (t : Tableau n μ) (p : Bool) :
    (signedMultiplicity a t p : ℂ) = (Nat.card (Equiv.Perm (Fin n)) : ℂ)⁻¹ *
      ∑ g : Equiv.Perm (Fin n), ((2:ℂ)⁻¹*((spechtRep a).character g ^ 2 +
        flipSign ℂ p * (spechtRep a).character (g^2))) * (spechtRep t).character g⁻¹ := by
  let : Invertible (Nat.card (Equiv.Perm (Fin n)) : ℂ) := invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  exact signedSquare_intertwining_rank (V:=Specht a) (W:=Specht t) (spechtRep a) (spechtRep t) p

theorem signedMultiplicity_shape {n : ℕ} {α β μ ν : YoungDiagram} (h : α=β) (k : μ=ν)
    (a : Tableau n α) (b : Tableau n β) (t : Tableau n μ) (s : Tableau n ν) (p : Bool) :
    signedMultiplicity a t p = signedMultiplicity b s p := by
  apply Nat.cast_injective (R:=ℂ)
  rw [rank_formula,rank_formula,specht_char_shape h a b,specht_char_shape k t s]

theorem signedMultiplicity_source_transpose {n : ℕ} {α μ : YoungDiagram}
    (a : Tableau n α) (t : Tableau n μ) (p : Bool) :
    signedMultiplicity a t p = signedMultiplicity (transposeTableau a) t p := by
  apply Nat.cast_injective (R:=ℂ)
  rw [rank_formula,rank_formula]
  congr 1; apply Finset.sum_congr rfl; intro g _
  rw [char_specht_transpose a g,char_specht_transpose a (g^2)]
  simp only [map_pow,mul_pow,show signC g ^ 2 = 1 from (pow_two _).trans (signC_mul_self g),one_mul]

#print axioms signedMultiplicity_source_transpose
#print axioms signedMultiplicity_shape
end
end KiwiLean.S0047
