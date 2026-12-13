import KiwiLean.P6b.TwoPartRate
import KiwiLean.P6b.TwoPartCore

/-! The selected-edge estimate for the actual integer burden in a
two-class core plus isolates. There is no separate entropy, mismatch,
rate, or selected-subgraph premise. -/
namespace KiwiLean.P6b.TwoPart
open KiwiLean.P6a Extremes Finset
open scoped Classical
noncomputable section

theorem mixed_actual {b τ : ℝ} (hb : 0 < b) (hb' : b ≤ 1/2) (hτ : 0 < τ) :
    ∃ δ > 0, ∃ N : ℕ,
    ∀ {V X A : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X] [Nonempty X]
      [Fintype A] [DecidableEq A] (G : SimpleGraph V) [DecidableRel G.Adj]
      (e : X ⊕ A ≃ V) (f : X → Bool) (p : ℝ),
      let B := G.comap (baseMap e)
      N ≤ Fintype.card X → |partMass f true-b| ≤ δ →
      (∀ u, ((crossMiss B f u).card:ℝ) ≤ δ * Fintype.card X) →
      (∀ u v, f u = f v → ¬ B.Adj u v) →
      (∀ u v, ¬ G.Adj (returned e u) (returned e v)) →
      density G ≤ cap p (Fintype.card V) →
      gridVolume G ≤ coreFraction (colorPart f false).card (colorPart f true).card *
        (U b (burden p (Fintype.card V) (Fintype.card A) (colorPart f true).card) + τ) := by
  have hb₁ : b < 1 := by linarith
  have hv (i : Bool) : b ≤ pairMass b i := by
    cases i
    · change b ≤ 1-b
      linarith
    · exact le_rfl
  have hs : ∑ i, pairMass b i = 1 := by rw [Fintype.sum_bool]; simp [pairMass]
  have hc' (i : Bool) : 1-pairMass b (!i) = pairMass b i := by cases i <;> simp [pairMass]
  obtain ⟨d,hd,x,hx,M,hM⟩ := mixed_core_bound hb hb₁.le hv hs Bool.not
    (by intro i; cases i <;> decide) hc' hτ
  obtain ⟨y,hy,L,hL⟩ := low_volume hb hb₁ hx hτ
  let δ := min (min x y) (min d (x^2))
  have hδ : 0 < δ := lt_min (lt_min hx hy) (lt_min hd (by positivity))
  refine ⟨δ,hδ,max M L,?_⟩
  intro V X A _ _ _ _ _ _ _ G _ e f p B hn hm hmiss hc ha hp
  let h := burden p (Fintype.card V) (Fintype.card A) (colorPart f true).card
  have hh : h ≤ (mixedEdges G e).card := mixed_burden G e f hp hc ha
  have hreg : Regular B f (pairMass b) d x :=
    independent_regular B f hc (hm.trans ((min_le_left _ _).trans (min_le_left _ _)))
      (fun u ↦ (hmiss u).trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)))
  let R := Real.exp ((Fintype.card X:ℝ)*
    ((∑ i, pairMass b i * Real.log (pairMass b i))-x))
  rcases le_total R (gridVolume B) with hr|hr
  · have H := hM V X A G e f h (max_le_iff.mp hn).1 hreg hr hh
    rwa [pair_weight f] at H
  · have hsize := pair_color_size f
    have H := hL (colorPart f false).card (colorPart f true).card
      (by rw [hsize]; exact (max_le_iff.mp hn).2)
      (by rw [hsize]; exact hm.trans ((min_le_left _ _).trans (min_le_right _ _)))
    rw [hsize] at H
    refine (Fibers.projected_le G e).trans (hr.trans (H.trans ?_))
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (U_interval hb.le hb₁.le h).1)
      (by unfold coreFraction; positivity)

#print axioms mixed_actual
end
end KiwiLean.P6b.TwoPart
