import KiwiLean.P6b.TwoPartRescale
import KiwiLean.P6b.TwoPartIsolate
import KiwiLean.P6b.PairSweepTheorem

/-! P6b §4: apply the pair lemma to the rescaled simultaneous fiber.
The threshold in the mesh size works for every subset of labels at once. -/
namespace KiwiLean.P6b.TwoPart
open KiwiLean.P6a Finset Filter Topology
open scoped Classical
noncomputable section

variable {A I : Type} [Fintype A] [Fintype I] [DecidableEq A] [DecidableEq I]

theorem selected_edge_cost (G : SimpleGraph (A ⊕ I)) [DecidableRel G.Adj]
    {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) {h : ℕ} (hh : h ≤ G.edgeFinset.card)
    (hA : ∀ u v, ¬ G.Adj (.inl u) (.inl v)) (hI : ∀ i j, ¬ G.Adj (.inr i) (.inr j))
    (c : (A ⊕ I) → ℝ) (cu : ∀ u, c (.inl u) = 1) (ci : ∀ i, b ≤ c (.inr i))
    {K : ℕ} (hK : 0 < K) (S : Finset ((A ⊕ I) → ℕ))
    (hc : ∀ z ∈ S, ∀ v, (z v:ℝ) ≤ c v*K)
    (he : ∀ z ∈ S, ∀ u i, G.Adj (.inl u) (.inr i) → z (.inl u)+z (.inr i) ≤ K) :
    (S.card:ℝ)/(K:ℝ)^Fintype.card (A ⊕ I) ≤
      U b h*(1+2/(K:ℝ))^Fintype.card (A ⊕ I) * ∏ v, (c v+1/K) := by
  let C := fun v ↦ ⌊c v*K⌋₊
  have C₁ (u) : C (.inl u) = K := by simp [C,cu]
  have C₂ (i) : b*K ≤ (C (.inr i):ℝ)+1 :=
    (mul_le_mul_of_nonneg_right (ci i) (Nat.cast_nonneg _)).trans (Nat.lt_floor_add_one _).le
  have C₃ (v) : 0 ≤ c v := by
    rcases v with u|i
    · rw [cu]; exact zero_le_one
    · exact hb.trans (ci i)
  have H := rescaled_box G hb hb' hA hI hK C C₁ C₂ S
    (fun z hz v ↦ Nat.le_floor (hc z hz v)) he
  have hpair : 1-b+b*pairVolume G ≤ U b h := by
    unfold U
    apply add_le_add le_rfl
    have H' := mul_le_mul_of_nonneg_left (pairVolume_bound G) hb
    rw [mul_one_div] at H'
    exact H'.trans (div_le_div_of_nonneg_left hb (by positivity)
      (add_le_add (Nat.cast_le.mpr hh) le_rfl))
  have hu : 0 ≤ U b h := by rw [U]; exact add_nonneg (sub_nonneg.mpr hb') (by positivity)
  have hK' : (0:ℝ) < K := Nat.cast_pos.mpr hK
  have hpow : ((K:ℝ)+2)/K = 1+2/(K:ℝ) := by rw [add_div,div_self hK'.ne']
  have hprod : (∏ v, ((C v:ℝ)+1)) / (K:ℝ)^Fintype.card (A ⊕ I) ≤
      ∏ v, (c v+1/K) := by
    have p : (K:ℝ)^Fintype.card (A ⊕ I) = ∏ _v : A ⊕ I, (K:ℝ) := by simp
    rw [p,← prod_div_distrib]
    refine prod_le_prod₀ (fun _ _ ↦ by positivity) fun v _ ↦ ?_
    rw [add_div]
    exact add_le_add ((div_le_iff₀ hK').mpr
      (Nat.floor_le (mul_nonneg (C₃ v) hK'.le))) le_rfl
  refine (div_le_div_of_nonneg_right H (by positivity)).trans ?_
  rw [hpow,mul_div_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_right hpair (by positivity)) hprod
    (div_nonneg (prod_nonneg fun _ _ ↦ by positivity) (by positivity)) (by positivity)

/-- Uniform simultaneous selected-edge bound in the original coordinates.
Only the endpoint lower cap b enters the multiplier; the other caps
remain in the exact box product. -/
theorem selected_edge_limit (G : SimpleGraph (A ⊕ I)) [DecidableRel G.Adj]
    {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) {h : ℕ} (hh : h ≤ G.edgeFinset.card)
    (hA : ∀ u v, ¬ G.Adj (.inl u) (.inl v)) (hI : ∀ i j, ¬ G.Adj (.inr i) (.inr j))
    (c : (A ⊕ I) → ℝ) (cu : ∀ u, c (.inl u) = 1) (ci : ∀ i, b ≤ c (.inr i))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ K : ℕ in atTop, ∀ S : Finset ((A ⊕ I) → ℕ),
      (∀ z ∈ S, ∀ v, (z v:ℝ) ≤ c v*K) →
      (∀ z ∈ S, ∀ u i, G.Adj (.inl u) (.inr i) → z (.inl u)+z (.inr i) ≤ K) →
      (S.card:ℝ)/(K:ℝ)^Fintype.card (A ⊕ I) ≤ U b h*(∏ v, c v)+ε := by
  have ht : Tendsto (fun K : ℕ ↦ (K:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h₁ : Tendsto (fun K : ℕ ↦ 1+2/(K:ℝ)) atTop (𝓝 1) := by
    simpa only [add_zero] using (ht.const_div_atTop (2:ℝ)).const_add 1
  have h₂ : Tendsto (fun K : ℕ ↦ ∏ v, (c v+1/K)) atTop (𝓝 (∏ v, c v)) := by
    refine tendsto_finsetProd univ fun v _ ↦ ?_
    simpa only [add_zero] using (ht.const_div_atTop (1:ℝ)).const_add (c v)
  have H := ((h₁.pow (Fintype.card (A ⊕ I))).const_mul (U b h)).mul h₂
  rw [one_pow,mul_one] at H
  filter_upwards [eventually_gt_atTop 0,H.eventually_lt_const
    (lt_add_of_pos_right (U b h * ∏ v, c v) hε)] with K hK hl
  intro S hc he
  exact (selected_edge_cost G hb hb' hh hA hI c cu ci hK S hc he).trans hl.le

#print axioms selected_edge_cost
#print axioms selected_edge_limit
end
end KiwiLean.P6b.TwoPart
