import KiwiLean.P6b.TwoPartModel
import KiwiLean.P6b.TwoPartActual

/-! A direct form of the reciprocal estimate on any colored core.
The chains and their indices are constructed, not supplied. -/
namespace KiwiLean.P6b.TwoPart
open KiwiLean.P6a Finset
open scoped Classical
noncomputable section

theorem reciprocal_split {b τ : ℝ} (hb : 0 < b) (hb' : b ≤ 1/2)
    (hτ : 0 < τ) (hτ' : τ < 1) :
    ∃ δ > 0, ∃ N : ℕ,
    ∀ {V X A : Type} [Fintype V] [DecidableEq V] [PartialOrder V] [Nonempty V]
      [Fintype X] [Nonempty X] [Fintype A]
      (e : X ⊕ A ≃ V) (f : X → Bool) (p : ℝ),
      let G := (compGraph V)ᶜ
      let B := G.comap (baseMap e)
      N ≤ Fintype.card X → |partMass f true-b| ≤ δ →
      (∀ u, ((crossMiss B f u).card:ℝ) ≤ δ * Fintype.card X) →
      (∀ a, ((touched e a).card:ℝ) ≤ δ * Fintype.card X) →
      (∀ u v, f u = f v → ¬ B.Adj u v) →
      (∀ u v, ¬ G.Adj (returned e u) (returned e v)) →
      (comparisons V:ℝ) ≤ p*((Fintype.card V).choose 2:ℝ) →
      (1-τ)*series b (burden p (Fintype.card V) (Fintype.card A) (colorPart f true).card) ≤
        (extensions V:ℝ)*coreFraction (colorPart f false).card (colorPart f true).card := by
  obtain ⟨x,hx,L,hL⟩ := reciprocal_actual hb hb' hτ hτ'
  obtain ⟨M,hM⟩ := exists_nat_gt (4/b)
  let δ := min x (b/8)
  refine ⟨δ,lt_min hx (by positivity),max L M,?_⟩
  intro V X A _ _ _ _ _ _ _ e f p G B hn hm hmiss ht hc ha hp
  let m := (colorPart f false).card
  let j := (colorPart f true).card
  have hs := pair_color_size f
  have hn' : 0 < (Fintype.card X:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hj : 2 ≤ j := by
    have h₁ := (div_lt_iff₀ hb).mp
      (hM.trans_le (Nat.cast_le.mpr (max_le_iff.mp hn).2))
    have h₂ : b/2 * Fintype.card X ≤ (j:ℝ) := (le_div_iff₀ hn').mp
      (show b/2 ≤ partMass f true by
        linarith only [hb,(abs_le.mp (hm.trans (min_le_right _ _))).1])
    exact_mod_cast (show (2:ℝ) ≤ j by linarith only [h₁,h₂])
  have hdef (z : ℕ) (hz : (z:ℝ) ≤ δ*Fintype.card X) : z ≤ threshold b (m+j) := by
    rw [hs]
    exact Nat.le_floor (hz.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hn'.le))
  obtain ⟨F,hF,hi,he⟩ := chain_model e f hc ha (fun u ↦ hdef _ (hmiss u))
    (fun a ↦ hdef _ (ht a))
  have hnear : |(j:ℝ)/(m+j:ℕ)-b| ≤ x := by rw [hs]; exact hm.trans (min_le_left _ _)
  exact hL F p ((max_le_iff.mp hn).1.trans_eq hs.symm) hj hnear hF hi he hp

#print axioms reciprocal_split
end
end KiwiLean.P6b.TwoPart
