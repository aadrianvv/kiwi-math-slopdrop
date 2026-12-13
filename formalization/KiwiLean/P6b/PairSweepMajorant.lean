import KiwiLean.P6b.PairSweepLimit

/-! A fixed shift of the mesh passes from eventual to all-grid bounds. -/
namespace KiwiLean.P6b
open KiwiLean.P6a Finset Filter
open scoped Topology
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

theorem pairGrid_cube_bound (G : SimpleGraph V) (K : ℕ) :
    (pairGrid G K).card ≤ (K+1)^(Fintype.card V) := by
  classical
  unfold pairGrid
  exact (card_filter_le _ _).trans_eq (by simp [Fintype.card_piFinset])

theorem pairGrid_shifted_majorant (G : SimpleGraph V) (hV : Nonempty V)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℕ, ∀ K : ℕ, ((pairGrid G K).card : ℝ) ≤
      (pairVolume G + ε) * ((K:ℝ)+L)^(Fintype.card V) := by
  have hc : 0 < pairVolume G + ε := add_pos_of_nonneg_of_pos (pairVolume_nonneg G) hε
  have ht := (pairVolume_tendsto G).eventually_lt_const
    (show pairVolume G < pairVolume G + ε by linarith)
  obtain ⟨K0, hK0⟩ := eventually_atTop.mp (ht.and (eventually_gt_atTop 0))
  have hN : 0 < Fintype.card V := Fintype.card_pos (h := hV)
  have htbig := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
    (((K0:ℝ)+1)^(Fintype.card V)/(pairVolume G+ε))
  obtain ⟨L,hL⟩ := (htbig.and (eventually_ge_atTop 1)).exists
  have hL₁ : 1 ≤ (L:ℝ) := by exact_mod_cast hL.2
  have hLpow : (L:ℝ) ≤ (L:ℝ)^(Fintype.card V) :=
    le_self_pow₀ hL₁ hN.ne'
  refine ⟨L,fun K ↦ ?_⟩
  by_cases hk : K0 ≤ K
  · have hh := hK0 K hk
    refine ((div_lt_iff₀ (pow_pos (Nat.cast_pos.mpr hh.2) _)).mp hh.1).le.trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right (by positivity)) _) hc.le
  · have hk' : (K:ℝ)+1 ≤ (K0:ℝ)+1 := by exact_mod_cast (show K+1≤K0+1 by omega)
    have hcube : ((pairGrid G K).card : ℝ) ≤ ((K:ℝ)+1)^(Fintype.card V) := by
      exact_mod_cast pairGrid_cube_bound G K
    have hLmul := (div_le_iff₀ hc).mp hL.1
    calc
      _ ≤ ((K:ℝ)+1)^(Fintype.card V) := hcube
      _ ≤ ((K0:ℝ)+1)^(Fintype.card V) := pow_le_pow_left₀ (by positivity) hk' _
      _ ≤ (pairVolume G+ε) * L := by simpa [mul_comm] using hLmul
      _ ≤ (pairVolume G+ε) * ((K:ℝ)+L)^(Fintype.card V) := by
        apply mul_le_mul_of_nonneg_left _ hc.le
        exact hLpow.trans (pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) L)
          (show (L:ℝ) ≤ (K:ℝ)+L by linarith [Nat.cast_nonneg (α := ℝ) K]) _)

#print axioms pairGrid_shifted_majorant
end
end KiwiLean.P6b
