module

public import KiwiLean.P6a.StableGrid
public import KiwiLean.P6a.StableVolumeBasic
public import KiwiLean.P6a.GraphRates

/-! The clique polytope and the complementary stable-set polytope
satisfy the volume-product bound. This gives both rates for stable sets. -/
@[expose] public section
namespace KiwiLean.P6a
open Finset Filter Real

variable {V : Type} [Fintype V] [DecidableEq V]

private theorem stable_zero_dim (G : SimpleGraph V) (hn : Fintype.card V = 0) :
    StableLower G 1 := by
  refine ⟨0, fun k => ?_⟩
  have he : (0 : V → ℕ) ∈ stableGrid G (k+0) := by
    simpa using StableHull.zero G (Nat.cast_nonneg (α := ℝ) k)
  rw [hn, pow_zero, one_mul]
  exact Nat.one_le_cast.mpr (card_pos.mpr ⟨_, he⟩)

/-- Stable-set analogue of the grid pyramid bound. -/
theorem stable_grid_pyramid [Nonempty V] {G : SimpleGraph V} {x : V → ℝ}
    (hx : ∀ i, 0 < x i) (hs : StableHull G 1 x) {a : V → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hl : ∀ i, StableLower (dropVertex G i) (a i)) :
    StableLower G ((∑ i, x i * a i) / Fintype.card V) :=
  pyramid_count_lower (C := fun i k ↦ (stableGrid (dropVertex G i) k).card)
    (D := fun k ↦ (stableGrid G k).card) hx ha
    (fun _ _ _ h ↦ card_le_card (stableGrid_mono _ h)) (stable_pyramid hx hs) hl

/-- Pair the optimal primal point with the marginal vector of a tight clique law.
Its cliques are independent in the complementary graph. -/
theorem stable_mahler (G : SimpleGraph V) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ GridLower G a ∧ StableLower Gᶜ b ∧
      1 ≤ ((Fintype.card V).factorial : ℝ) * a * b := by
  refine mahler_of_dual (@StableLower) (@stable_zero_dim) ?_ _ rfl G
  intro W _ _ _ H u v b μ h hm hv hb hB
  refine stable_grid_pyramid hv ?_ hb hB
  rw [funext hm]
  exact h.stableHull

theorem stableVolume_compGraph (V : Type) [Fintype V] [DecidableEq V] [PartialOrder V] :
    stableVolume (compGraph V) = gridVolume (compGraph V) := by
  apply tendsto_nhds_unique (stableVolume_limit _)
  simpa only [stableGrid_compGraph] using (gridVolume_limit (compGraph V))

theorem stable_volume_extensions (V : Type) [Fintype V] [DecidableEq V] [PartialOrder V] :
    stableVolume (compGraph V) = (extensions V : ℝ) / (Fintype.card V).factorial :=
  (stableVolume_compGraph V).trans (volume_extensions V)

theorem stable_volume_product (G : SimpleGraph V) :
    1 ≤ ((Fintype.card V).factorial : ℝ) * gridVolume G * stableVolume Gᶜ := by
  obtain ⟨a,b,ha,hb,hl,hr,h⟩ := stable_mahler G
  exact h.trans (mul_le_mul (mul_le_mul_of_nonneg_left hl.le_volume (by positivity))
    hr.le_volume hb (mul_nonneg (by positivity) (gridVolume_nonneg G)))

/-- Uniform finite form of the stable-set volume bounds. The two sides use
complementary hypotheses, each allowing a fixed slack in the density. -/
theorem stable_graph_rates {h : ℝ → ℝ} (H : Scalar.Profile h) {p ε : ℝ}
    (hp : 0 < p) (hp' : p < 1) (he : 0 < ε) :
    ∃ δ > 0, ∃ N : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
      (G : SimpleGraph V) [DecidableRel G.Adj], N ≤ Fintype.card V → density G ≤ p+δ →
      stableVolume G ≤ exp ((Fintype.card V:ℝ)*(-h p + ε)) ∧
      exp ((Fintype.card V:ℝ)*(h p - ε)) ≤
        ((Fintype.card V).factorial:ℝ) * stableVolume Gᶜ := by
  obtain ⟨δ,hd,N,hN⟩ := grid_upper H hp hp' he
  refine ⟨δ,hd,N,?_⟩
  intro V _ _ _ G _ hn hg
  have hb := (hN V G hn hg).volume_le
  refine ⟨(stableVolume_le_gridVolume G).trans hb,?_⟩
  rw [show (Fintype.card V:ℝ)*(h p-ε) = -((Fintype.card V:ℝ)*(-h p+ε)) by ring,
    exp_neg,← one_div,div_le_iff₀ (exp_pos _)]
  refine (stable_volume_product G).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_left hb (mul_nonneg (by positivity) (stableVolume_nonneg Gᶜ))

end KiwiLean.P6a
