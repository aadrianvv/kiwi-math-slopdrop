import KiwiLean.P6b.MultipartiteAsymptotic
import KiwiLean.P6b.ColorSlots
import KiwiLean.P6b.EntropyPrefactor

/-! P6b §§2,3. Apply the multipartite estimate to the actual color
classes, then Stirling to their factorial quotient. No independence
inside the classes is needed in this step. -/
namespace KiwiLean.P6b
open Finset Filter KiwiLean.P6a
open scoped Topology
noncomputable section

variable {V : ℕ → Type} [∀ j, Fintype (V j)] {I : Type} [Fintype I] [Nonempty I]

omit [Nonempty I] in
theorem color_total {W : Type} [Fintype W] (c : W → I) :
    ∑ i, (colorPart c i).card = Fintype.card W := by
  simpa only [Fintype.card_sigma,Fintype.card_fin] using Fintype.card_congr (colorSlots c)

/-- Positive limiting proportions give a common lower bound for
every part, uniformly in the label. -/
theorem color_size_lower [∀ j, Nonempty (V j)]
    (c : ∀ j, V j → I) (v : I → ℝ)
    (hv : ∀ i, 0 < v i)
    (hm : ∀ i, Tendsto (fun j ↦ partMass (c j) i) atTop (𝓝 (v i))) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ j in atTop, ∀ i,
      η * Fintype.card (V j) ≤ ((colorPart (c j) i).card : ℝ) := by
  obtain ⟨a,_,ha⟩ := exists_min_image (univ : Finset I) v univ_nonempty
  refine ⟨v a/2,half_pos (hv a),eventually_all.mpr ?_⟩
  intro i
  have hlt : v a/2 < v i := (half_lt_self (hv a)).trans_le (ha i (mem_univ _))
  filter_upwards [(hm i).eventually (lt_mem_nhds hlt)] with j hj
  exact (le_div_iff₀ (by positivity : (0 : ℝ) < Fintype.card (V j))).mp hj.le

omit [Fintype I] [Nonempty I] in
theorem color_size_growth (c : ∀ j, V j → I)
    (hn : Tendsto (fun j ↦ (Fintype.card (V j) : ℝ)) atTop atTop)
    {η : ℝ} (hη : 0 < η)
    (hs : ∀ᶠ j in atTop, ∀ i, η * Fintype.card (V j) ≤ ((colorPart (c j) i).card : ℝ))
    (i : I) : Tendsto (fun j ↦ (colorPart (c j) i).card) atTop atTop := by
  refine tendsto_atTop.2 fun b ↦ ?_
  filter_upwards [hs,hn.eventually (eventually_ge_atTop ((b : ℝ)/η))] with j hj hk
  apply (Nat.cast_le (α := ℝ)).mp
  have hh := (div_le_iff₀ hη).mp hk
  rw [mul_comm] at hh
  exact hh.trans (hj i)

theorem color_stirling (c : ∀ j, V j → I)
    (hn : Tendsto (fun j ↦ Fintype.card (V j)) atTop atTop)
    (hs : ∀ i, Tendsto (fun j ↦ (colorPart (c j) i).card) atTop atTop) :
    Tendsto (fun j ↦
      ((∏ i, ((colorPart (c j) i).card.factorial : ℝ)) / (Fintype.card (V j)).factorial) /
        massPrefactor (fun i ↦ (colorPart (c j) i).card) (Fintype.card (V j)))
      atTop (𝓝 1) := by
  let m := fun j i ↦ (colorPart (c j) i).card
  have hpos : ∀ᶠ j in atTop, ∀ i, 0 < m j i :=
    eventually_all.mpr (fun i ↦ (hs i).eventually (eventually_gt_atTop 0))
  refine (factorial_ratio_relative m _ hs hn).congr' ?_
  filter_upwards [hn.eventually (eventually_gt_atTop 0),hpos] with j hj hk
  rw [stirlingModel_ratio_eq_massPrefactor (m j) _ hj hk (color_total (c j))]

/-- The factor tends to one without any convergence assumption on
the actual graph volume. -/
theorem chamber_mass_upper [LinearOrder I] [∀ j, DecidableEq (V j)] [∀ j, Nonempty (V j)]
    (G : ∀ j, SimpleGraph (V j)) (c : ∀ j, V j → I) (v : I → ℝ) (Δ : ℕ → ℕ)
    (hv : ∀ i, 0 < v i)
    (hn : Tendsto (fun j ↦ (Fintype.card (V j) : ℝ)) atTop atTop)
    (hm : ∀ i, Tendsto (fun j ↦ partMass (c j) i) atTop (𝓝 (v i)))
    (hΔ : Tendsto (fun j ↦ (Δ j : ℝ)/Fintype.card (V j)) atTop (𝓝 0))
    (hc : ∀ᶠ j in atTop, ∀ x, (crossMiss (G j) (c j) x).card ≤ Δ j) :
    ∀ b : ℝ, 1 < b → ∀ᶠ j in atTop,
      gridVolume (G j) ≤ b * massPrefactor (fun i ↦ (colorPart (c j) i).card)
        (Fintype.card (V j)) := by
  obtain ⟨η,hη,hsize⟩ := color_size_lower c v hv hm
  have hn' : Tendsto (fun j ↦ Fintype.card (V j)) atTop atTop := by
    refine tendsto_atTop.2 fun b ↦ ?_
    filter_upwards [hn.eventually (eventually_ge_atTop (b : ℝ))] with j hj
    exact Nat.cast_le.mp hj
  have hst := color_stirling c hn' (color_size_growth c hn hη hsize)
  obtain ⟨ε,hε,hbound⟩ := Chamber.multipartite_asymptotic
    (G := G) (m := fun j i ↦ (colorPart (c j) i).card)
    (fun j ↦ colorSlots (c j)) hη hn' hΔ
    (hc.mono (fun j h ↦ colorSlots_missing (G j) (c j) (Δ j) h)) hsize
  let A (j : ℕ) := (∏ i, ((colorPart (c j) i).card.factorial : ℝ)) /
    (Fintype.card (V j)).factorial
  let M (j : ℕ) := massPrefactor (fun i ↦ (colorPart (c j) i).card) (Fintype.card (V j))
  have hlim : Tendsto (fun j ↦ A j/M j * (1+ε j)) atTop (𝓝 1) := by
    simpa only [add_zero,mul_one] using hst.mul (hε.const_add 1)
  intro b hb
  filter_upwards [hlim.eventually (gt_mem_nhds hb),hbound,
    hst.eventually (lt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with j hj hk hp
  have hA : 0 < A j := by unfold A; positivity
  have hM : 0 < M j := (div_pos_iff_of_pos_left hA).mp hp
  have hh : A j/M j * (1+ε j) < b := hj
  rw [div_mul_eq_mul_div] at hh
  calc
    gridVolume (G j) ≤ A j * (1+ε j) := by
      unfold A
      rw [div_mul_eq_mul_div]
      exact hk.2
    _ ≤ b * M j := ((div_lt_iff₀ hM).mp hh).le

#print axioms color_stirling
#print axioms chamber_mass_upper
end
end KiwiLean.P6b
