import KiwiLean.P6b.ColorSaturation
import KiwiLean.P6b.SmallDisplacement

/-! P6b §4: an actual integer sits immediately above n b(q) on
a saturating sequence of graphs with the structural partition. -/
namespace KiwiLean.P6b
open Filter KiwiLean.P6a Deletion
open scoped Topology
noncomputable section

theorem small_order_of_saturation
    {I : Type} [Fintype I] [LinearOrder I] [Nonempty I]
    {V : ℕ → Type} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)] [∀ j, Nonempty (V j)]
    {t : ℕ} {H : ℝ → ℝ} {p : ℝ}
    (h : Scalar.Profile H) (ht : 1 ≤ t)
    (hl : 1/((t : ℝ)+1) < p) (hu : p < 1/(t : ℝ))
    (i₀ : I) (hI : Fintype.card I = t+1)
    (G : ∀ j, SimpleGraph (V j)) [∀ j, DecidableRel (G j).Adj]
    (c : ∀ j, V j → I) (Δ : ℕ → ℕ)
    (hn : Tendsto (fun j ↦ (Fintype.card (V j) : ℝ)) atTop atTop)
    {q : ℕ → ℝ} (hq : Tendsto q atTop (𝓝 p))
    (hm : ∀ i, Tendsto (fun j ↦ partMass (c j) i) atTop (𝓝 (branchMass t p i₀ i)))
    (hΔ : Tendsto (fun j ↦ (Δ j : ℝ)/Fintype.card (V j)) atTop (𝓝 0))
    (hc : ∀ᶠ j in atTop, ∀ x, (crossMiss (G j) (c j) x).card ≤ Δ j)
    (hind : ∀ᶠ j in atTop, ∀ x y, (G j).Adj x y → c j x ≠ c j y)
    (hd : ∀ᶠ j in atTop, density (G j) ≤ q j)
    (hsat : Tendsto (fun j ↦ gridVolume (G j)/
      normalizer (prefactor t) H ((t : ℝ)/2) (Fintype.card (V j)) (q j)) atTop (𝓝 1)) :
    (∀ᶠ j in atTop, (Fintype.card (V j) : ℝ)*smallMass t (q j) ≤
      ((colorPart (c j) i₀).card : ℝ)) ∧
    Tendsto (fun j ↦ ((colorPart (c j) i₀).card : ℝ) -
      (Fintype.card (V j) : ℝ)*smallMass t (q j)) atTop (𝓝 0) := by
  have hgap := colorEntropyGap_tendsto_zero h ht hl hu i₀ hI G c Δ hn hq hm hΔ hc hind hd hsat
  have hcol : ∀ᶠ j in atTop, ∑ i, partMass (c j) i ^ 2 ≤ q j := by
    filter_upwards [hind,hd] with j hi hj
    exact (collision_le_of_independent (G j) (c j) hi).trans hj
  obtain ⟨hlow,hlim⟩ := small_displacement_of_gap h ht hl hu i₀ hI (fun j ↦ partMass (c j))
    (fun j ↦ Fintype.card (V j)) hq hm (Eventually.of_forall (fun j ↦ partMass_sum (c j)))
    hcol hgap
  have he (j : ℕ) :
      (Fintype.card (V j) : ℝ)*(partMass (c j) i₀-smallMass t (q j)) =
        ((colorPart (c j) i₀).card : ℝ)-(Fintype.card (V j) : ℝ)*smallMass t (q j) := by
    rw [mul_sub]
    congr 1
    exact mul_div_cancel₀ _ (by positivity : (Fintype.card (V j) : ℝ) ≠ 0)
  refine ⟨?_,hlim.congr' (Eventually.of_forall he)⟩
  filter_upwards [hlow] with j hj
  rw [← sub_nonneg,← he]
  exact mul_nonneg (Nat.cast_nonneg _) hj

#print axioms small_order_of_saturation
end
end KiwiLean.P6b
