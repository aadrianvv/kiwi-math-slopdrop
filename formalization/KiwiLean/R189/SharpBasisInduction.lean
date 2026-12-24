import KiwiLean.R189.SharpPairGeometry
import KiwiLean.R189.MatchedBasisGramSchmidt

/-! # The actual sharp Gram–Schmidt window from initialized masses -/

namespace KiwiLean.R189.SharpBasisInduction

open Module MeasureTheory Set
open KiwiLean.R189.SharpPairGeometry KiwiLean.R189.SharpRadiusBudget
  KiwiLean.R189.SharpPeelScales KiwiLean.R189.SharpEndpointWindow
  KiwiLean.R189.MatchedRankInduction KiwiLean.R189.MatchedBasisGramSchmidt
  KiwiLean.R189.IntrinsicProjection KiwiLean.R189.MatchedZeroLayer
  KiwiLean.R189.LatticeGaussianPoisson KiwiLean.R189.MatchedProjection

noncomputable section
universe u

set_option maxHeartbeats 1500000 in
theorem exists_sharp_basis_window_rank (β : ℝ) (βPositive : 0 < β) (βLe : β ≤ 1 / 10) :
    ∃ h₀ : ℕ, 65536 ≤ h₀ ∧
      ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E]
      (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] {n : ℕ} {σ : ℝ},
      0 < n → finrank ℝ E ≤ n → SharpEligible β n (finrank ℝ E) σ →
      (1 / 2 : ℝ) ≤ ZLattice.covolume L volume → ZLattice.covolume L volume ≤ 2 →
      theta L σ 0 ≤ 2 → theta (integralDual L) σ 0 ≤ 2 →
      HasBoundedGSBasis L (1 / sharpWindowT β n h₀) (sharpWindowT β n h₀) := by
  obtain ⟨h₀, h₀Large, pair⟩ := exists_sharp_matched_pair_rank β βPositive βLe
  refine ⟨h₀, h₀Large, ?_⟩
  intro E _ _ _ _ _ L _ _ n σ nPositive dim allowed low high mass dual
  let T := sharpWindowT β n h₀
  have iterate : ∀ k : ℕ, ∀ (F : Type u) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F],
      finrank ℝ F = k → k ≤ n →
      ∀ (X : Submodule ℤ F) [DiscreteTopology X] [IsZLattice ℝ X] {τ : ℝ},
        SharpEligible β n (finrank ℝ F) τ →
        (1 / 2 : ℝ) ≤ ZLattice.covolume X volume → ZLattice.covolume X volume ≤ 2 →
        theta X τ 0 ≤ 2 → theta (integralDual X) τ 0 ≤ 2 →
        HasBoundedGSBasis X (1 / T) T := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro F _ _ _ _ _ rank kn X _ _ τ eligibility lo hi pm dm
      by_cases small : k ≤ h₀ + 1
      · have nRealPositive : 0 < (n : ℝ) := by exact_mod_cast nPositive
        have τPositive : 0 < τ :=
          (div_pos (mul_pos (Real.exp_pos _) (sharpStart_pos β n)) (pow_pos nRealPositive 2)).trans_le
            (sharpEligible_uniform_lower nPositive eligibility)
        exact exists_sharp_stop_basis_in_window X βPositive nPositive τPositive
          (rank.symm ▸ small) eligibility pm dm
      · have large : h₀ + 1 ≤ finrank ℝ F := by omega
        obtain ⟨v, _, vPrimitive, endpointV, w, _, wPrimitive, endpointW, dropped, disc,
          spans, eligibleNext, massNext, dualNext, _, loNext, hiNext⟩ :=
          pair X large (rank.symm ▸ kn) eligibility lo hi pm dm
        let plane := realNormalPlane (v.1 : F)
        let proj := intrinsicProject X (v.1 : F)
        let plane₂ := realNormalPlane (w.1 : plane)
        let residual := intrinsicZeroLayer proj (w.1 : plane)
        let : MeasurableSpace plane₂ := borel plane₂
        let : BorelSpace plane₂ := ⟨rfl⟩
        let : DiscreteTopology residual := disc
        let : IsZLattice ℝ residual := ⟨spans⟩
        have dropped' : finrank ℝ plane₂ = k - 2 := dropped.trans (congrArg (fun x : ℕ => x - 2) rank)
        have rkDrop : finrank ℝ plane₂ < k := by omega
        obtain ⟨m, b, bBounds⟩ := ih (finrank ℝ plane₂) rkDrop plane₂ rfl (by omega) residual
          eligibleNext loNext hiNext massNext dualNext.le
        have vNonzero : (v.1 : F) ≠ 0 := fun hz => v.2 (Subtype.ext hz)
        obtain ⟨c, _, head, middle, tail⟩ :=
          exists_basis_matched_gramSchmidt_lengths X vNonzero vPrimitive w.2 wPrimitive b
        refine ⟨(m + 1) + 1, c, ?_⟩
        intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · exact head.symm ▸ endpointV
        · refine Fin.lastCases ?_ (fun j => ?_) j
          · exact tail.symm ▸ endpointW
          · exact (middle j).symm ▸ bBounds j
  exact iterate (finrank ℝ E) E rfl dim L allowed low high mass dual

end
end KiwiLean.R189.SharpBasisInduction
