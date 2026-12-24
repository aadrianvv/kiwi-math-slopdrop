import KiwiLean.P5a.LaunchInfluence

namespace KiwiLean.P5a.Crossing.Dual.Launch
open MeasureTheory ProbabilityTheory Filter Set Local
open scoped ENNReal

noncomputable section
set_option maxHeartbeats 1000000

variable {R : ℝ} {N i j k m n : ℕ} {ω : Tape} {s : State} {p : Proposal}
  {π : Measure Proposal} [IsProbabilityMeasure π] {E : Set Tape} {f : ℝ → ℝ}

open scoped Classical Topology

variable {d δ C τ : ℝ} {w : ℕ → Bool}

theorem missing_launch (hr : 1 ≤ R) (hp : ∀ᵐ p ∂π, live p)
    (hτ : 0 < τ) (hπ : 0 < π.real (wide τ)) (hk : k < N)
    (d : ℝ) (w : ℕ → Bool) :
    (1/2:ℝ)^N ≤ (source π).real (selected R d N k w) +
      (16 * stripCost π τ * (∑ u ∈ Finset.Ioo k N, risk π R (threat R d N w k u))) *
        (1/2:ℝ)^N := by
  have hr' : 0 < R := by linarith
  let L (u : ℕ) := loss R N u w (threat R d N w k u)
  have he : spells R N w ≤ᵐ[source π] selected R d N k w ∪ ⋃ u ∈ Finset.Ioo k N, L u :=
    unsafe_cover hr' hp hk d w
  have hh : (source π).real (spells R N w) ≤
      (source π).real (selected R d N k w ∪ ⋃ u ∈ Finset.Ioo k N, L u) :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae he)
  rw [word_probability hp hr'] at hh
  refine hh.trans ((measureReal_union_le _ _).trans (add_le_add le_rfl ?_))
  rw [Finset.mul_sum,Finset.sum_mul]
  exact (measureReal_biUnion_finset_le _ L).trans (Finset.sum_le_sum fun u hu =>
    signed_loss hr hp hτ hπ (Finset.mem_Ioo.mp hu).2 w (threat_meas R d N w k u))

/-- Uniform in word length, sign pattern, and edge. No conditioning or
independence claim is needed for different retained crossings. -/
theorem controlled_launch (hp : ∀ᵐ p ∂π, live p) (hi : Integrable envelope π)
    (hδ : 0 < δ) (hC : 0 ≤ C) :
    ∀ᶠ R : ℝ in atTop, ∀ N k : ℕ, k < N → ∀ w : ℕ → Bool,
      controlled R (δ*R) C N k w →
      (1/2:ℝ)^(N+1) ≤ (source π).real (selected R (δ*R) N k w) := by
  obtain ⟨τ,hτ,hπ⟩ := wide_mass hp
  have ht := ((tail_limit hp hi hδ).const_mul (48*C)).const_mul (16*stripCost π τ)
  rw [mul_zero,mul_zero] at ht
  filter_upwards [eventually_ge_atTop 1,ht.eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with R hr he
  intro N k hk w hc
  have hsmall : 16*stripCost π τ * (48*C *
      ∫ p, (excess (δ*R)).indicator envelope p ∂π) < 1/2 := he
  have hn := stripCost_pos hτ hπ
  have hh := (mul_le_mul_of_nonneg_left (total_risk hr hp hi hC hc)
    (show 0 ≤ 16*stripCost π τ by positivity)).trans hsmall.le
  have hu := mul_le_mul_of_nonneg_right hh (show 0 ≤ (1/2:ℝ)^N by positivity)
  rw [pow_succ]
  linarith only [hu,missing_launch hr hp hτ hπ hk (δ*R) w]

end
end KiwiLean.P5a.Crossing.Dual.Launch