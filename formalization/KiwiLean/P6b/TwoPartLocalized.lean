import KiwiLean.P6b.TwoPartCancel
import KiwiLean.P6b.TwoPartGeometry

/-! P6b §4: the fixed-error mixed-edge upper bound, after exact
factorial cancellation. The missing-neighbor tolerance precedes all
choices of selected edges and their endpoint set. -/
namespace KiwiLean.P6b.TwoPart
open KiwiLean.P6a Spread Finset
open scoped Classical
noncomputable section

theorem U_interval {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) (h : ℕ) :
    0 ≤ U b h ∧ U b h ≤ 1 := by
  have hh : b/((h:ℝ)+1) ≤ b :=
    div_le_self hb (le_add_of_nonneg_left (Nat.cast_nonneg h))
  unfold U
  exact ⟨add_nonneg (sub_nonneg.mpr hb') (by positivity),by linarith⟩

theorem localized_bound {J : Type} [Fintype J] [LinearOrder J] [Nonempty J]
    {v : J → ℝ} {b τ : ℝ} (hb : 0 < b) (hb' : b ≤ 1) (hv : ∀ j, b ≤ v j)
    (hs : ∑ j, v j = 1) (hτ : 0 < τ) :
    ∃ d : ℝ, 0 < d ∧ ∀ (I : Type) [Fintype I] [DecidableEq I] (g : I → J)
      (η : ℝ), 0 < η →
    ∃ δ > 0, ∃ N : ℕ,
    ∀ (V W A : Type) [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] [Nonempty W]
      [Fintype A] [DecidableEq A] (G : SimpleGraph V) (e : W ⊕ (A ⊕ I) ≃ V)
      (F : SimpleGraph (A ⊕ I)) [DecidableRel F.Adj]
      (c : W → J) (k : I → J) (R : I → Finset W) (h : ℕ),
      let B := G.comap (baseMap e)
      N ≤ Fintype.card W →
      (∀ j, |partMass c j - v j| ≤ δ) →
      (∀ w, ((crossMiss B c w).card:ℝ) ≤ d * Fintype.card W) →
      (mismatch B.Adj (fun x y ↦ c x ≠ c y):ℝ) ≤ δ^2 * (Fintype.card W:ℝ)^2 →
      Real.exp ((Fintype.card W:ℝ)*((∑ j, v j * Real.log (v j))-δ)) ≤ gridVolume B →
      (∀ i, 1-v (k i) = v (g i)) →
      (∀ i, ∀ w ∈ R i, c w = k i) →
      (∀ i, η * Fintype.card W ≤ ((R i).card:ℝ)) →
      (∀ i, ∀ w ∈ R i, G.Adj (returned e (.inr i)) (baseMap e w)) →
      (∀ u z, ¬ F.Adj (.inl u) (.inl z)) → (∀ i j, ¬ F.Adj (.inr i) (.inr j)) →
      (∀ u i, F.Adj (.inl u) (.inr i) → G.Adj (returned e (.inl u)) (returned e (.inr i))) →
      h ≤ F.edgeFinset.card →
      gridVolume G ≤ productWeight (restore g (fun j ↦ (colorPart c j).card))
        (Fintype.card W + Fintype.card I) * (U b h + τ) := by
  obtain ⟨d,hd,hcancel⟩ := cancel_fiber hb hv hs hτ
  refine ⟨d,hd,?_⟩
  intro I _ _ g η hη
  obtain ⟨x,hx,N,hc⟩ := hcancel I g (Fintype.card I:ℝ)
  obtain ⟨δ,hδ,L,hgeo⟩ := linked_geometry (fun j ↦ hb.trans_le (hv j)) hs hx hη hx
  refine ⟨min x δ,lt_min hx hδ,max N L,?_⟩
  intro V W A _ _ _ _ _ _ _ G e F _ c k R h B hn hm hmiss hedit hr hcomp hcol hsz
    hlink hA hI hedge hh
  have hu := U_interval hb.le hb' h
  apply hc B c (U b h) (gridVolume G) (le_trans (le_max_left N L) hn)
    (fun j ↦ (hm j).trans (min_le_left _ _)) hmiss hu.1 hu.2
  have he := hedit.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (le_min hx.le hδ.le) (min_le_right _ _) 2)
    (sq_nonneg _))
  have hr' : Real.exp ((Fintype.card W:ℝ)*((∑ j, v j * Real.log (v j))-δ)) ≤
      gridVolume B :=
    le_trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (sub_le_sub_left (min_le_right _ _) _) (by positivity))) hr
  have hsmall (i : I) : b ≤ 1-v (k i)+x := by
    rw [hcomp i]
    exact (hv _).trans (le_add_of_nonneg_right hx.le)
  have H := hgeo V W A I G e F c k R b h (le_trans (le_max_right N L) hn)
    (fun j ↦ (hm j).trans (min_le_right _ _)) he hr' hcol hsz hlink hA hI hedge
    hb.le hb' hsmall hh
  simpa only [hcomp] using H

#print axioms localized_bound
end
end KiwiLean.P6b.TwoPart
