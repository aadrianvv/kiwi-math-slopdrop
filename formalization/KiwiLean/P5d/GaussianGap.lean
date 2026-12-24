import KiwiLean.P5d.FiniteGaussian
import KiwiLean.P5d.GapScore

/-! A Gaussian gap score in unscaled walk coordinates is precisely
the corresponding uniform-grid score after Brownian rescaling. -/
namespace KiwiLean.P5d
open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section

variable {d : ℕ}

private theorem scale_gap {g r : ℝ} (hr : 0 < r)
    {x y : ℕ → VectorD d} {N : ℕ} (h : ∀ i < N, y i = r • x i) :
    chainLength (GapStep g) N x = chainLength (GapStep (r*g)) N y := by
  have hc (u : Finset ℕ) (hu : u ⊆ range N) :
      Chain (GapStep g) x u ↔ Chain (GapStep (r*g)) y u := by
    have hh (i : ℕ) (hi : i ∈ u) (j : ℕ) (hj : j ∈ u) (a : Fin d) :
        y i a + r*g < y j a ↔ x i a + g < x j a := by
      rw [h i (mem_range.mp (hu hi)),h j (mem_range.mp (hu hj)),Pi.smul_apply,Pi.smul_apply,
        smul_eq_mul,smul_eq_mul,← mul_add,mul_lt_mul_iff_right₀ hr]
    exact ⟨fun i' i hi j hj hij a ↦ (hh i hi j hj a).mpr (i' _ hi _ hj hij a),
      fun i' i hi j hj hij a ↦ (hh i hi j hj a).mp (i' _ hi _ hj hij a)⟩
  apply le_antisymm
  · obtain ⟨u,hu,hu',he⟩ := chain_attained (GapStep g) N x
    exact he.symm.trans_le (le_optimum hu ((hc u hu).mp hu'))
  · obtain ⟨u,hu,hu',he⟩ := chain_attained (GapStep (r*g)) N y
    exact he.symm.trans_le (le_optimum hu ((hc u hu).mpr hu'))

theorem finiteGaussian_gap (S : Matrix (Fin d) (Fin d) ℝ) (m : ℕ) (g : ℝ) :
    finiteGaussian S (gapScore g) (m+1) =
      gapMean (wiener S) m ((Real.sqrt (m+1:ℕ))⁻¹ * g) := by
  rw [finiteGaussian_path S (gap_wordScore g d)]
  apply integral_congr_ae
  filter_upwards [(wiener_spec S).start] with f hf
  change (gapScore g (m+1) (normalizedWord m f):ℝ) =
    (gapScore ((Real.sqrt (m+1:ℕ))⁻¹ * g) (m+1) (gridWord (Nat.succ_pos m) f):ℝ)
  apply Nat.cast_inj.mpr
  rw [grid_gap_score]
  exact scale_gap (by positivity) (fun _ hi ↦ normalized_node hf hi)

#print axioms finiteGaussian_gap
end
end KiwiLean.P5d