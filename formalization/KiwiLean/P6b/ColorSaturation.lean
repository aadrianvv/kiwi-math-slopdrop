import KiwiLean.P6b.IndependentUpper

/-! P6b §4: saturation at any moving threshold forces the entropy
deficit of the inherited independent classes to vanish at scale n. -/
namespace KiwiLean.P6b
open Filter KiwiLean.P6a Deletion
open scoped Topology
noncomputable section

/-- Only the eventual lower estimate on the normalized volume is
required; the matching upper bound comes from the same argument. -/
theorem vanishing_gap_of_saturation {U L : ℕ → ℝ}
    (hU : ∀ a : ℝ, a < 1 → ∀ᶠ j in atTop, a < U j)
    (hL : ∀ᶠ j in atTop, 0 ≤ L j)
    (hbound : ∀ b : ℝ, 1 < b → ∀ᶠ j in atTop, U j ≤ b * Real.exp (-L j)) :
    Tendsto L atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  have ha := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (half_pos hε))
  have hb := Real.one_lt_exp_iff.mpr (half_pos hε)
  filter_upwards [hU _ ha,hL,hbound _ hb] with j hj hk hl
  have he := hj.trans_le hl
  rw [← Real.exp_add,Real.exp_lt_exp] at he
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hk]
  linarith only [he]

theorem colorEntropyGap_tendsto_zero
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
    Tendsto (fun j ↦ colorEntropyGap (c j) H (q j)) atTop (𝓝 0) := by
  have ht' : 0 < (t : ℝ) := Nat.cast_pos.mpr ht
  have hp : p < 1 := hu.trans_le ((div_le_one ht').mpr (Nat.one_le_cast.mpr ht))
  refine vanishing_gap_of_saturation (fun _ ha ↦ hsat.eventually (lt_mem_nhds ha)) ?_
    (moving_upper_with_gap h ht hl hu i₀ hI G c Δ hn hq hm hΔ hc)
  filter_upwards [hind,hd,hq.eventually (gt_mem_nhds hp)] with j hi hj hk
  exact colorEntropyGap_nonneg (G j) h (c j) hi hj hk.le

#print axioms vanishing_gap_of_saturation
#print axioms colorEntropyGap_tendsto_zero
end
end KiwiLean.P6b
