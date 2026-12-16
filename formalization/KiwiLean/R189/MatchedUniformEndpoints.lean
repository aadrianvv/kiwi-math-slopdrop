import KiwiLean.R189.MatchedWidthBudget
import KiwiLean.R189.BoundedRankStop

/-!
# One uniform Gram–Schmidt window for the coarse matched argument

These bounds keep the exact shell radius inequalities, the determinant
window and the finite rank stop. This is the coarse construction, not
the sharp `n^(16+ε)` argument.
-/

namespace KiwiLean.R189.MatchedUniformEndpoints

open MatchedPrimalDualPeel MatchedRankInduction MatchedWidthBudget
open WindingShellCore WindingContractionArithmetic SecondPeelScales BoundedRankStop
open Module MeasureTheory
noncomputable section

private theorem unit_endpoints {n h : ℕ} {s σ D a b : ℝ}
    (rank : 8194 ≤ h) (rankLe : h ≤ n)
    (sPos : 0 < s) (sLe : s ≤ σ) (σOne : σ ≤ 1)
    (Dlo : (1/2 : ℝ) ≤ D) (Dhi : D ≤ 2)
    (aLo : shellRadius h (firstWidth σ) / 2 ≤ a)
    (aHi : a ≤ 2 * shellRadius h (firstWidth σ))
    (bLo : shellRadius (h-1) (secondWidth h a D)/2 ≤ b)
    (bHi : b ≤ 2 * shellRadius (h-1) (secondWidth h a D)) :
    let cap := 2 * ((n : ℝ)+1) / s ^ 7
    (1 ≤ a ∧ a ≤ cap) ∧ (1/(4*cap) ≤ 1/b ∧ 1/b ≤ 4) := by
  intro cap
  have hR : (8194 : ℝ) ≤ (h : ℝ) := by exact_mod_cast rank
  have hnR : (h : ℝ) ≤ (n : ℝ) := by exact_mod_cast rankLe
  have σPos := sPos.trans_le sLe
  have H : (0:ℝ) ≤ (h:ℝ) := by positivity
  have pLo := Real.pi_gt_three
  have pHi := Real.pi_lt_four
  have pPos : (0:ℝ) < 2 * Real.pi := by positivity
  have nOne : (1:ℝ) ≤ (n:ℝ)+1 := by linarith [(show 0 ≤ (n : ℝ) from Nat.cast_nonneg n)]
  have sqrtLo : (2:ℝ) ≤ peelRadius (h:ℝ) := by
    unfold peelRadius
    apply Real.le_sqrt_of_sq_le
    exact (le_div_iff₀ pPos).2 (by nlinarith)
  have sqrtHi : peelRadius (h:ℝ) ≤ (n:ℝ)+1 := by
    unfold peelRadius
    calc
      _ ≤ Real.sqrt ((n:ℝ)+1) := by
        apply Real.sqrt_le_sqrt
        apply (div_le_iff₀ pPos).2
        nlinarith [mul_nonneg (show 0 ≤ (n:ℝ) from Nat.cast_nonneg n)
          (show 0 ≤ 2*Real.pi-1 by linarith)]
      _ ≤ (n:ℝ)+1 := (Real.sqrt_le_left (by positivity)).2 (by nlinarith)
  have σpow : (0:ℝ) < σ^7 := pow_pos σPos _
  have spow : (0:ℝ) < s^7 := pow_pos sPos _
  have Blo : (1:ℝ) ≤ firstWidth σ := by
    exact (le_div_iff₀ σpow).2 (by simpa using pow_le_one₀ σPos.le σOne)
  have Bhi : firstWidth σ ≤ 1/s^7 := by
    exact one_div_le_one_div_of_le spow (pow_le_pow_left₀ sPos.le sLe _)
  have a1 : 1 ≤ a := by
    unfold shellRadius at aLo
    have q := mul_le_mul Blo sqrtLo (by norm_num : (0:ℝ) ≤ 2) (by positivity)
    linarith
  have ac : a ≤ cap := by
    unfold shellRadius at aHi
    have q := mul_le_mul Bhi sqrtHi (show 0 ≤ peelRadius (h:ℝ) by linarith) (by positivity)
    dsimp [cap]
    linarith [show 2 * ((n:ℝ)+1) / s^7 = 2 * ((1/s^7) * ((n:ℝ)+1)) by ring]
  have Dp : 0 < D := by linarith
  have aPos : 0 < a := by linarith
  have rewrite := second_shellRadius_eq (show 3 ≤ h by omega) a D
  rw [rewrite] at bLo bHi
  have hlo : a/2 ≤ a/D := by
    exact div_le_div_of_nonneg_left aPos.le Dp Dhi
  have hhi : a/D ≤ 2*a := by
    have q := div_le_div_of_nonneg_left aPos.le (by norm_num : (0:ℝ) < 1/2) Dlo
    linarith [show a/(1/2:ℝ)=2*a by ring]
  have b1 : 1/4 ≤ b := by linarith
  have bp : 0 < b := by linarith
  have bc : b ≤ 4*cap := by linarith
  refine ⟨⟨a1, ac⟩, one_div_le_one_div_of_le bp bc, ?_⟩
  have q := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1/4) b1
  norm_num at q
  simpa only [one_div] using q

/-- Absolute lower width after any number of matched pairs. -/
def uniformWidth (n : ℕ) : ℝ := Real.exp (-100) / ((n : ℝ)+1)^102

/-- Both peeled endpoints and the bounded-rank stop lie in this window. -/
def uniformLo (n : ℕ) : ℝ :=
  min (1 / (4 * (2 * ((n : ℝ)+1) / uniformWidth n ^ 7)))
      (projectionFactor ^ 8192 * gaussianNormFloor (uniformWidth n))

def uniformHi (n : ℕ) : ℝ :=
  max (2 * ((n : ℝ)+1) / uniformWidth n ^ 7) (8193 / gaussianNormFloor (uniformWidth n))

universe u

/-- The actual coarse two-sided recursion yields one uniformly bounded
Gram–Schmidt window from the source's initial width and mass invariant. -/
theorem exists_uniform_gs_basis_at_common_rank {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] (n : ℕ)
    (nPos : 0 < n) (dimLe : finrank ℝ E ≤ n)
    (initial : HasMatchedMassInvariant L (1 / ((n : ℝ)+1)^2)) :
    HasBoundedGSBasis L (uniformLo n) (uniformHi n) := by
  have nOne : (1 : ℝ) ≤ (n : ℝ)+1 := by linarith [(show 0 ≤ (n : ℝ) from Nat.cast_nonneg n)]
  have sPos : 0 < uniformWidth n := by unfold uniformWidth; positivity
  have sOne : uniformWidth n ≤ 1 := by
    unfold uniformWidth
    apply (div_le_iff₀ (by positivity)).2
    simp only [one_mul]
    exact (Real.exp_le_one_iff.mpr (by norm_num)).trans (one_le_pow₀ nOne)
  have cap4 : 4 ≤ 2*((n:ℝ)+1) / uniformWidth n ^ 7 := by
    have nTwo : (2 : ℝ) ≤ (n : ℝ)+1 := by
      have h : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast nPos
      linarith
    apply (le_div_iff₀ (pow_pos sPos _)).2
    linarith [pow_le_one₀ sPos.le sOne (n := 7)]
  have capPos : 0 < 2*((n:ℝ)+1) / uniformWidth n ^ 7 := by positivity
  have lowOne : 1 / (4 * (2*((n:ℝ)+1) / uniformWidth n ^ 7)) ≤ 1 := by
    apply (div_le_iff₀ (by positivity)).2
    linarith
  apply exists_bounded_basis_of_matched_steps (Eligible n) (uniformLo n) (uniformHi n)
  · exact fun large eligible => eligible_advance large eligible
  · intro h σ D a b large eligible σPos σRank detLo detHi aLow aHigh bLow bHigh
    have hs : uniformWidth n ≤ σ := eligible_lower nPos eligible
    have hr : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast (show 1 ≤ h by omega)
    have σOne : σ ≤ 1 := σRank.trans ((div_le_iff₀ (by positivity)).2 (by simpa using hr))
    obtain ⟨⟨a1, aC⟩, bC, b4⟩ :=
      unit_endpoints large eligible.1 sPos hs σOne detLo detHi aLow aHigh bLow bHigh
    exact ⟨⟨(min_le_left _ _).trans (lowOne.trans a1), aC.trans (le_max_left _ _)⟩,
      ⟨(min_le_left _ _).trans bC, b4.trans (cap4.trans (le_max_left _ _))⟩⟩
  · intro F _ _ _ _ _ L' _ _ σ small eligible invariant
    have hs : uniformWidth n ≤ σ := eligible_lower nPos eligible
    have coeff : 0 ≤ Real.sqrt (Real.log 2 / Real.pi) := Real.sqrt_nonneg _
    have floors : gaussianNormFloor (uniformWidth n) ≤ gaussianNormFloor σ :=
      mul_le_mul_of_nonneg_right hs coeff
    obtain ⟨m, basis, bounds⟩ := exists_bounded_basis_at_matched_stop L' small invariant
    refine ⟨m, basis, fun i => ?_⟩
    have lo := mul_le_mul_of_nonneg_left floors (show 0 ≤ projectionFactor ^ 8192 by
      unfold projectionFactor
      positivity)
    have hi := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 8193)
      (gaussianNormFloor_pos sPos) floors
    exact ⟨(min_le_right _ _).trans (lo.trans (bounds i).1),
      (bounds i).2.trans (hi.trans (le_max_right _ _))⟩
  · exact ⟨dimLe, ∅, Finset.empty_subset _, (PeelRadiusBudget.scaleAt_empty n).symm⟩
  · exact initial

/-- In particular, one can choose the ambient dimension itself. -/
theorem exists_uniform_gs_basis {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (nPos : 0 < finrank ℝ E)
    (initial : HasMatchedMassInvariant L (1 / ((finrank ℝ E : ℝ)+1)^2)) :
    HasBoundedGSBasis L (uniformLo (finrank ℝ E)) (uniformHi (finrank ℝ E)) :=
  exists_uniform_gs_basis_at_common_rank L _ nPos le_rfl initial

end

end KiwiLean.R189.MatchedUniformEndpoints
