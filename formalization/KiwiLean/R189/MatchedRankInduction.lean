import KiwiLean.R189.MatchedPrimalDualPeel
import KiwiLean.R189.MatchedBasisGramSchmidt

/-!
# Finite rank induction for an actual R189 basis

The induction starts from the actual matched-pair invariant and uses
the precise Gram–Schmidt list of the algebraic and Euclidean splice.
A numerical radius invariant and the bounded-rank stopping bounds
remain explicit inputs. Source: PROOF.md:278–330.
-/

noncomputable section

open Set Module MeasureTheory
open KiwiLean.R189.MatchedProjection KiwiLean.R189.LatticeGaussianPoisson
open KiwiLean.R189.WindingShellCore KiwiLean.R189.WindingShell KiwiLean.R189.SecondPeelScales
open KiwiLean.R189.IntrinsicProjection KiwiLean.R189.MatchedZeroLayer
open KiwiLean.R189.MatchedPrimalDualPeel KiwiLean.R189.MatchedBasisGramSchmidt

namespace KiwiLean.R189.MatchedRankInduction

universe u

/-- A basis of the actual lattice with every Gram–Schmidt length
in one fixed window. The basis index size is inferred from the lattice. -/
def HasBoundedGSBasis {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : Submodule ℤ E) (lo hi : ℝ) : Prop :=
  ∃ n : ℕ, ∃ b : Basis (Fin n) ℤ L, ∀ i, lo ≤ gsLength b i ∧ gsLength b i ≤ hi

/-- R189's inductive rank/width and two-sided small-mass invariant
with determinant in [1/2,2]. -/
def HasMatchedMassInvariant {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (L : Submodule ℤ E) (σ : ℝ) : Prop :=
  0 < σ ∧ σ ≤ 1 / (Module.finrank ℝ E : ℝ) ∧
    (1 / 2 : ℝ) ≤ ZLattice.covolume L volume ∧ ZLattice.covolume L volume ≤ 2 ∧
    theta L σ 0 ≤ 2 ∧ theta (integralDual L) σ 0 ≤ 2

/-- Mathematical finite iteration of the actual invariant, with
explicit width-admissibility, shell-endpoint and stopping contracts.
The recursive case constructs a genuine basis in the original lattice. -/
theorem exists_bounded_basis_of_matched_steps (eligible : ℕ → ℝ → Prop) (lo hi : ℝ)
    (advance : ∀ {h σ}, 8194 ≤ h → eligible h σ →
      eligible (h - 2) (scaleAfterTwo h σ))
    (endsBound : ∀ {h : ℕ} {σ D a b : ℝ}, 8194 ≤ h → eligible h σ →
      0 < σ → σ ≤ 1 / (h : ℝ) →
      (1 / 2 : ℝ) ≤ D → D ≤ 2 →
      shellRadius h (firstWidth σ) / 2 ≤ a → a ≤ 2 * shellRadius h (firstWidth σ) →
      shellRadius (h - 1) (secondWidth h a D) / 2 ≤ b →
      b ≤ 2 * shellRadius (h - 1) (secondWidth h a D) →
      (lo ≤ a ∧ a ≤ hi) ∧ (lo ≤ 1 / b ∧ 1 / b ≤ hi))
    (stop : ∀ (F : Type u) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
      (L : Submodule ℤ F) [DiscreteTopology L] [IsZLattice ℝ L] {σ : ℝ},
      Module.finrank ℝ F < 8194 → eligible (Module.finrank ℝ F) σ →
      HasMatchedMassInvariant L σ → HasBoundedGSBasis L lo hi)
    (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] {σ : ℝ}
    (eligibleHere : eligible (Module.finrank ℝ E) σ) (invariant : HasMatchedMassInvariant L σ) :
    HasBoundedGSBasis L lo hi := by
  have iterate : ∀ k : ℕ, ∀ (F : Type u) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F],
      Module.finrank ℝ F = k →
      ∀ (X : Submodule ℤ F) [DiscreteTopology X] [IsZLattice ℝ X] {τ : ℝ},
        eligible k τ → HasMatchedMassInvariant X τ → HasBoundedGSBasis X lo hi := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro F _ _ _ _ _ rank X _ _ τ allowed ready
      by_cases small : Module.finrank ℝ F < 8194
      · exact stop F X small (rank.symm ▸ allowed) ready
      · have large : 8194 ≤ Module.finrank ℝ F := le_of_not_gt small
        have allowedF : eligible (Module.finrank ℝ F) τ := rank.symm ▸ allowed
        obtain ⟨τPositive, τRank, Dlow, Dhigh, massX, massDual⟩ := ready
        obtain ⟨v, vShell, vPrimitive, w, wShell, wPrimitive, dim, disc, spans,
          widthPos, widthRank, primal, dual, _, detLow, detHigh⟩ :=
          exists_matched_pair X large τPositive τRank Dlow Dhigh massX massDual
        let plane := realNormalPlane (v.1 : F)
        let next := intrinsicProject X (v.1 : F)
        let plane₂ := realNormalPlane (w.1 : plane)
        let residual := intrinsicZeroLayer next (w.1 : plane)
        let width := scaleAfterTwo (Module.finrank ℝ F) τ
        let : MeasurableSpace plane₂ := borel plane₂
        let : BorelSpace plane₂ := ⟨rfl⟩
        let : DiscreteTopology residual := disc
        let : IsZLattice ℝ residual := ⟨spans⟩
        have dim' : Module.finrank ℝ plane₂ = k - 2 := dim.trans (congrArg (fun x : ℕ => x - 2) rank)
        have drop : Module.finrank ℝ plane₂ < k := by
          have kLarge : 8194 ≤ k := rank ▸ large
          omega
        have eligibleNext : eligible (Module.finrank ℝ plane₂) width := by
          rw [show Module.finrank ℝ plane₂ = Module.finrank ℝ F - 2 from dim]
          exact advance large allowedF
        have nextInvariant : HasMatchedMassInvariant residual width :=
          ⟨widthPos, widthRank, detLow, detHigh, primal, dual.le⟩
        obtain ⟨n, b, bBounds⟩ := ih (Module.finrank ℝ plane₂) drop plane₂ rfl residual eligibleNext nextInvariant
        have vNonzero : (v.1 : F) ≠ 0 := fun hz => v.2 (Subtype.ext hz)
        obtain ⟨c, _, head, middle, tail⟩ :=
          exists_basis_matched_gramSchmidt_lengths X vNonzero vPrimitive w.2 wPrimitive b
        have endpointBounds := endsBound large allowedF τPositive τRank Dlow Dhigh
          vShell.1 vShell.2
          (show shellRadius (Module.finrank ℝ F - 1)
            (secondWidth (Module.finrank ℝ F) ‖(v.1 : F)‖ (ZLattice.covolume X volume)) / 2 ≤
              ‖(w.1 : plane)‖ by
            have firstDim := realNormalPlane_finrank vNonzero
            rw [← firstDim]
            exact wShell.1)
          (show ‖(w.1 : plane)‖ ≤ 2 * shellRadius (Module.finrank ℝ F - 1)
            (secondWidth (Module.finrank ℝ F) ‖(v.1 : F)‖ (ZLattice.covolume X volume)) by
            have firstDim := realNormalPlane_finrank vNonzero
            rw [← firstDim]
            exact wShell.2)
        refine ⟨(n + 1) + 1, c, ?_⟩
        intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · exact head.symm ▸ endpointBounds.1
        · refine Fin.lastCases ?_ (fun j => ?_) j
          · exact tail.symm ▸ endpointBounds.2
          · exact (middle j).symm ▸ bBounds j
  exact iterate (Module.finrank ℝ E) E rfl L eligibleHere invariant

end KiwiLean.R189.MatchedRankInduction
