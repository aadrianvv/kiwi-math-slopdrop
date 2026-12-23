import OAI.RepresentationTheory.Saxl.SpechtSubmodule
import Mathlib.Data.Fintype.Card
/-! An actual j-letter antisymmetrizer cannot pair nontrivially with any locally
equivariant image of words in fewer than j colors. This is the pigeonhole form
of the restriction obstruction needed in the top/bottom allocation argument. -/
namespace KiwiLean.S0047
noncomputable section
open OAI.Saxl

private lemma collision {a d n : ℕ} (u : Fin a ↪ Fin n)
    (w : Fin n → Fin d) (hd : d < a) : ∃ i j, i ≠ j ∧ w (u i)=w (u j) := by
  by_contra hn
  push Not at hn
  have hh : Function.Injective (w ∘ u) := by
    intro i j e
    by_contra he
    exact hn i j he e
  have h := Fintype.card_le_of_injective (w ∘ u) hh
  simp only [Fintype.card_fin] at h
  omega

theorem alternating_orthogonal_low_words {n j d D : ℕ} (u : Fin j ↪ Fin n) (hd : d < j)
    (z : WordSpace n D) (A : WordSpace n d →ₗ[ℂ] WordSpace n D)
    (hz : ∀ i k, i ≠ k → wordRep n D (Equiv.swap (u i) (u k)) z = -z)
    (hA : ∀ i k, i ≠ k → ∀ v, A (wordRep n d (Equiv.swap (u i) (u k)) v) =
      wordRep n D (Equiv.swap (u i) (u k)) (A v))
    (v : WordSpace n d) : dotProduct z (A v) = 0 := by
  classical
  have one (w : Fin n → Fin d) : dotProduct z (A (Pi.single w 1)) = 0 := by
    obtain ⟨i,k,hik,he⟩ := collision u w hd
    let τ := Equiv.swap (u i) (u k)
    have hs : w ∘ τ = w := by
      funext a
      by_cases h : a=u i
      · subst a; simpa only [Function.comp_apply,τ,Equiv.swap_apply_left] using he.symm
      by_cases h' : a=u k
      · subst a; simpa only [Function.comp_apply,τ,Equiv.swap_apply_right] using he
      simp only [Function.comp_apply,τ,Equiv.swap_apply_of_ne_of_ne h h']
    have hv : wordRep n d τ (Pi.single w 1) = Pi.single w 1 := by rw [wordRep_single]; simpa only [τ,Equiv.swap_inv] using congrArg (fun w : Fin n → Fin d => Pi.single w (1:ℂ)) hs
    have H := wordPair_move τ z (A (Pi.single w 1))
    have ih : τ⁻¹ = τ := Equiv.swap_inv _ _
    rw [hz i k hik,ih,←hA i k hik,hv,neg_dotProduct] at H
    exact CharZero.neg_eq_self_iff.mp H
  have he : v = ∑ w, v w • Pi.single w (1:ℂ) := by funext w; simp [Pi.single_apply]
  rw [he,map_sum,dotProduct_sum]
  apply Finset.sum_eq_zero
  intro w _
  rw [map_smul,dotProduct_smul,one,smul_zero]

#print axioms alternating_orthogonal_low_words
end
end KiwiLean.S0047
