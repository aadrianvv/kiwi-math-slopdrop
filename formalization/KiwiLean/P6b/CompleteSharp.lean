import KiwiLean.P6b.CompleteProfile

/-! Sharpness of the moving-density graph bound for complete multipartite
graphs with equal large classes and one smaller class. -/
namespace KiwiLean.P6b.Deletion
open KiwiLean.P6a Finset Filter
open scoped Topology
noncomputable section

/-- Only convergence of the edge parameter is assumed. The large classes
are exactly equal in size, but both their sizes and the identity of the
small class may change. The denominator uses the graph's own density. -/
theorem complete_sharp {I : Type} [Fintype I] [LinearOrder I]
    {t : ℕ} {p : ℝ} {H : ℝ → ℝ} (h : Scalar.Profile H) (ht : 1 ≤ t)
    (hI : Fintype.card I = t+1)
    (hl : 1/((t : ℝ)+1) < p) (hu : p < 1/(t : ℝ))
    {V : ℕ → Type} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
    (G : ∀ j, SimpleGraph (V j)) [∀ j, DecidableRel (G j).Adj] (c : ∀ j, V j → I)
    (hn : Tendsto (fun j ↦ (Fintype.card (V j):ℝ)) atTop atTop)
    (hp : Tendsto (fun j ↦ density (G j)) atTop (𝓝 p))
    (hG : ∀ᶠ j in atTop, ∀ x y, (G j).Adj x y ↔ c j x ≠ c j y)
    (hc : ∀ᶠ j in atTop, EqualLarge (c j)) :
    Tendsto (fun j ↦ gridVolume (G j) / graphB t H (G j)) atTop (𝓝 1) := by
  let _ : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  let n (j : ℕ) := Fintype.card (V j)
  let m (j : ℕ) (i : I) := (colorPart (c j) i).card
  have hn' : Tendsto n atTop atTop := by
    refine tendsto_atTop.2 fun M ↦ ?_
    filter_upwards [hn.eventually (eventually_ge_atTop (M:ℝ))] with j hj
    exact Nat.cast_le.mp hj
  have hpos := hn'.eventually (eventually_gt_atTop 0)
  have he : ∀ᶠ j in atTop,
      (∀ i, smallMass t (density (G j)) ≤ partMass (c j) i) ∧
      (∀ i, 0 < m j i) ∧ massPrefactor (m j) (n j) = graphB t H (G j) := by
    filter_upwards [hpos,hG,hc] with j hj hg hshape
    let _ : Nonempty (V j) := Fintype.card_pos_iff.mp hj
    exact own_density h ht hI (G j) (c j) hg hshape
  have hcont : Continuous (smallMass t) := by
    unfold smallMass largeMass massGap
    fun_prop
  have hb : 0 < smallMass t p := (mass_equations ht hl hu).1
  have hlim : Tendsto (fun j ↦ smallMass t (density (G j))) atTop (𝓝 (smallMass t p)) :=
    (hcont.tendsto p).comp hp
  have hgrow (i : I) : Tendsto (fun j ↦ m j i) atTop atTop := by
    refine tendsto_atTop.2 fun M ↦ ?_
    filter_upwards [hpos,he,hlim.eventually_const_lt (show smallMass t p/2 < smallMass t p by linarith),
      hn.eventually (eventually_gt_atTop ((M:ℝ)/(smallMass t p/2)))] with j hj he' hx hN
    have hu' : smallMass t p/2 ≤ (m j i:ℝ) / n j := hx.le.trans (he'.1 i)
    have h₁ := (le_div_iff₀ (Nat.cast_pos.mpr hj)).mp hu'
    have h₂ := (div_lt_iff₀ (half_pos hb)).mp hN
    change (M:ℝ) < (n j:ℝ) * (smallMass t p/2) at h₂
    exact_mod_cast (show (M:ℝ) ≤ m j i by linarith only [h₁,h₂])
  apply (factorial_ratio_relative m n hgrow hn').congr'
  filter_upwards [hpos,hG,he] with j hj hg he'
  have hsum : ∑ i, m j i = n j := by
    simpa only [m,n,Fintype.card_sigma,Fintype.card_fin] using
      Fintype.card_congr (colorSlots (c j))
  rw [stirlingModel_ratio_eq_massPrefactor (m j) (n j) hj he'.2.1 hsum,he'.2.2,
    Chamber.complete_volume (G j) (c j) he'.2.1 hg]

#print axioms complete_sharp
end
end KiwiLean.P6b.Deletion
