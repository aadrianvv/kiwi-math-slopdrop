module

public import KiwiLean.P6a.GridVolume
public import KiwiLean.P6a.Universal

/-! Jordan volumes of clique polytopes. The inner and outer mesh counts
in GridVolume converge to the same value. -/
@[expose] public section
namespace KiwiLean.P6a
open Filter Real
variable {V : Type} [Fintype V] [DecidableEq V]

theorem volume_extensions (V : Type) [Fintype V] [DecidableEq V] [PartialOrder V] :
    gridVolume (compGraph V) = (extensions V : ℝ) / (Fintype.card V).factorial := by
  apply tendsto_nhds_unique (gridVolume_limit _)
  simpa only [grid_orders] using (orders_limit V)

theorem volume_product (G : SimpleGraph V) :
    1 ≤ ((Fintype.card V).factorial : ℝ) * gridVolume G * gridVolume Gᶜ := by
  obtain ⟨a,b,ha,hb,hl,hr,h⟩ := grid_mahler G
  exact h.trans (mul_le_mul (mul_le_mul_of_nonneg_left hl.le_volume (by positivity))
    hr.le_volume hb (mul_nonneg (by positivity) (gridVolume_nonneg G)))

/-- Uniform finite form of the graph volume bounds. The two sides use
complementary hypotheses, each allowing a fixed slack in the density. -/
theorem graph_rates {h : ℝ → ℝ} (H : Scalar.Profile h) {p ε : ℝ}
    (hp : 0 < p) (hp' : p < 1) (he : 0 < ε) :
    ∃ δ > 0, ∃ N : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
      (G : SimpleGraph V) [DecidableRel G.Adj], N ≤ Fintype.card V → density G ≤ p+δ →
      gridVolume G ≤ exp ((Fintype.card V:ℝ)*(-h p + ε)) ∧
      exp ((Fintype.card V:ℝ)*(h p - ε)) ≤
        ((Fintype.card V).factorial:ℝ) * gridVolume Gᶜ := by
  obtain ⟨δ,hd,N,hN⟩ := grid_upper H hp hp' he
  refine ⟨δ,hd,N,?_⟩
  intro V _ _ _ G _ hn hg
  have hb := (hN V G hn hg).volume_le
  refine ⟨hb,?_⟩
  rw [show (Fintype.card V:ℝ)*(h p-ε) = -((Fintype.card V:ℝ)*(-h p+ε)) by ring,
    exp_neg,← one_div,div_le_iff₀ (exp_pos _)]
  refine (volume_product G).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_left hb (mul_nonneg (by positivity) (gridVolume_nonneg Gᶜ))

end KiwiLean.P6a
