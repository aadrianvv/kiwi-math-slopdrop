import KiwiLean.R189.FactorDilation
import KiwiLean.R189.StableFactorFloors
import KiwiLean.R189.PrimitiveBasisGramSchmidt
import KiwiLean.R189.PreimageCovolume

/-!
# R189: actual stable-factor assembly and the ordered GS ratio

Choose a globally least positive-rank primitive slope. Reduce that
true factor at the fixed global rank budget and recur on the genuine
orthogonal quotient. Its minimum slope is no smaller, by the checked
preimage covolume product. The real integer splice preserves the
ordered Gram–Schmidt lists, so ratios across factors incur no product
of distortion bounds.
-/

noncomputable section

open Set Module MeasureTheory
open KiwiLean.R189.StableMinima KiwiLean.R189.MinimumSlope
open KiwiLean.R189.PrimitiveProjection KiwiLean.R189.PreimageCovolume
open KiwiLean.R189.StableFactorFloors KiwiLean.R189.FactorDilation
open KiwiLean.R189.PrimitiveBasisGramSchmidt KiwiLean.R189.MatchedBasisGramSchmidt
open KiwiLean.R189.MatchedUniformEndpoints KiwiLean.R189.BoundedRankStop
open scoped InnerProductSpace

namespace KiwiLean.R189.StableFiltration

universe u

/-- A true integer basis whose Gram–Schmidt lengths lie in one common
window times positive nondecreasing slopes. The incoming lower
slope is retained as an induction invariant, not as a new hypothesis
in the final theorem. -/
def HasOrderedScaledGSBasis {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : Submodule ℤ E) (incoming lo hi : ℝ) : Prop :=
  ∃ k : ℕ, ∃ b : Basis (Fin k) ℤ L, ∃ slope : Fin k → ℝ, Monotone slope ∧
    ∀ i, 0 < slope i ∧ incoming ≤ slope i ∧
      slope i * lo ≤ gsLength b i ∧ gsLength b i ≤ slope i * hi

/-- Least-slope induction using a common window for the selected factor
at each rank. This separates deterministic lattice geometry from the
choice of Gaussian scales used to construct the factor basis. -/
theorem exists_ordered_scaled_gs_basis_of_factor_window
    (n : ℕ) (lo hi : ℝ)
    (factorWindow : ∀ (F : Type u) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      [FiniteDimensional ℝ F] (X : Submodule ℤ F) [DiscreteTopology X] [IsZLattice ℝ X]
      (P : PrimitivePlane X), 0 < finrank ℝ P.1 → finrank ℝ P.1 ≤ n →
      (∀ R : PrimitivePlane X, 0 < finrank ℝ R.1 → normalizedSlope X P ≤ normalizedSlope X R) →
      ∃ r : ℕ, ∃ a : Basis (Fin r) ℤ (latticeIn X P.1), ∀ i,
        normalizedSlope X P * lo ≤ gsLength a i ∧
        gsLength a i ≤ normalizedSlope X P * hi)
    (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (dimLe : finrank ℝ E ≤ n) :
    HasOrderedScaledGSBasis L 0 lo hi := by
  have iterate : ∀ k : ℕ, ∀ (F : Type u) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      [FiniteDimensional ℝ F], finrank ℝ F = k → k ≤ n →
      ∀ (X : Submodule ℤ F) [DiscreteTopology X] [IsZLattice ℝ X] (incoming : ℝ),
        (∀ P : PrimitivePlane X, 0 < finrank ℝ P.1 → incoming ≤ normalizedSlope X P) →
        HasOrderedScaledGSBasis X incoming lo hi := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro F _ _ _ rank budget X _ _ incoming lower
      by_cases zero : k = 0
      · let : Subsingleton F := (Module.finrank_zero_iff (R := ℝ)).mp (rank.trans zero)
        exact ⟨0, Basis.empty X, (fun _ => 0), (fun i _ _ => i.elim0), fun i => i.elim0⟩
      · have rankPositive : 0 < finrank ℝ F := rank.symm ▸ Nat.pos_of_ne_zero zero
        obtain ⟨P, pPositive, minimum⟩ := exists_minimum_slope_primitive_plane X rankPositive
        let α := normalizedSlope X P
        have aPositive : 0 < α := Real.rpow_pos_of_pos (primitiveCovolume_pos X P) _
        have incomingLe : incoming ≤ α := lower P pPositive
        let S := P.1
        have factorBudget : finrank ℝ S ≤ n := (Submodule.finrank_le S).trans (rank.symm ▸ budget)
        obtain ⟨r, a, aBounds⟩ := factorWindow F X P pPositive factorBudget minimum
        let Q := quotientLattice X P
        have sumRank : finrank ℝ S + finrank ℝ Sᗮ = k :=
          S.finrank_add_finrank_orthogonal.trans rank
        have sPositive : 0 < finrank ℝ S := pPositive
        have drop : finrank ℝ Sᗮ < k := by omega
        have interface (R : PrimitivePlane Q) (rPositive : 0 < finrank ℝ R.1) :
            α ≤ normalizedSlope Q R :=
          normalizedSlope_le_in_quotient X P R pPositive rPositive minimum
        obtain ⟨s, b, slopeB, monoB, certB⟩ :=
          ih (finrank ℝ Sᗮ) drop Sᗮ rfl (drop.le.trans budget) Q α interface
        obtain ⟨c, head, tail⟩ := exists_basis_primitive_concat_lengths X P a b
        let slope : Fin (r + s) → ℝ := Fin.addCases (fun _ : Fin r => α) slopeB
        have slopeLeft (i : Fin r) : slope (Fin.castAdd s i) = α := Fin.addCases_left i
        have slopeRight (i : Fin s) : slope (Fin.natAdd r i) = slopeB i := Fin.addCases_right i
        have mono : Monotone slope := by
          intro i j
          refine Fin.addCases ?_ ?_ i
          · intro i'
            refine Fin.addCases ?_ ?_ j
            · intro j' _
              rw [slopeLeft, slopeLeft]
            · intro j' _
              rw [slopeLeft, slopeRight]
              exact (certB j').2.1
          · intro i'
            refine Fin.addCases ?_ ?_ j
            · intro j' impossible
              change r + i'.val ≤ j'.val at impossible
              omega
            · intro j' before
              rw [slopeRight, slopeRight]
              apply monoB
              change r + i'.val ≤ r + j'.val at before
              change i'.val ≤ j'.val
              omega
        refine ⟨r + s, c, slope, mono, ?_⟩
        intro i
        refine Fin.addCases ?_ ?_ i
        · intro j
          rw [slopeLeft, head]
          exact ⟨aPositive, incomingLe, aBounds j⟩
        · intro j
          rw [slopeRight, tail]
          exact ⟨(certB j).1, incomingLe.trans (certB j).2.1, (certB j).2.2⟩
  refine iterate (finrank ℝ E) E rfl dimLe L 0 ?_
  intro P _
  exact Real.rpow_nonneg (primitiveCovolume_pos L P).le _

/-- Finite least-slope induction on the actual ambient rank. Each
factor starts with its own normalized minimum bounds, and every
factor uses the same global rank budget n for the coarse window. -/
theorem exists_coarse_ordered_scaled_gs_basis (E : Type u)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (n : ℕ) (dimLe : finrank ℝ E ≤ n) :
    HasOrderedScaledGSBasis L 0 (uniformLo n) (uniformHi n) := by
  apply exists_ordered_scaled_gs_basis_of_factor_window n (uniformLo n) (uniformHi n) _ E L dimLe
  intro F _ _ _ X _ _ P pPositive factorBudget minimum
  let S := P.1
  let K := latticeIn X S
  let α := normalizedSlope X P
  let : MeasurableSpace S := borel S
  let : BorelSpace S := ⟨rfl⟩
  have aPositive : 0 < α := Real.rpow_pos_of_pos (primitiveCovolume_pos X P) _
  have detPower : ZLattice.covolume K volume = α ^ finrank ℝ S :=
    (normalizedSlope_pow_eq_covolume X P pPositive).symm
  exact exists_scaled_factor_gs_window K n pPositive factorBudget aPositive detPower
    (minimumSlope_primal_floor X P minimum) (minimumSlope_dual_floor X P pPositive minimum)

/-- Both actual coarse window endpoints are positive. -/
theorem coarse_window_pos (n : ℕ) : 0 < uniformLo n ∧ 0 < uniformHi n := by
  have widthPositive : 0 < uniformWidth n := by unfold uniformWidth; positivity
  have gaussianPositive := gaussianNormFloor_pos widthPositive
  have factorPositive : 0 < projectionFactor := by unfold projectionFactor; positivity
  constructor
  · unfold uniformLo
    exact lt_min (by positivity) (mul_pos (pow_pos factorPositive _) gaussianPositive)
  · unfold uniformHi
    exact (show 0 < 2 * ((n : ℝ) + 1) / uniformWidth n ^ 7 by positivity).trans_le (le_max_left _ _)

/-- The exact one-sided ordered ratio needed by the QR/shear endpoint.
Only a single coarse factor window ratio is paid, regardless of the
number of primitive factors or the gaps between their scales. -/
theorem exists_basis_ordered_gs_ratio (E : Type u)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (n : ℕ) (dimLe : finrank ℝ E ≤ n) :
    ∃ k : ℕ, ∃ b : Basis (Fin k) ℤ L, (∀ i, 0 < gsLength b i) ∧
      ∀ i j : Fin k, i ≤ j → gsLength b i ≤ (uniformHi n / uniformLo n) * gsLength b j := by
  obtain ⟨k, b, slope, mono, cert⟩ := exists_coarse_ordered_scaled_gs_basis E L n dimLe
  obtain ⟨loPositive, hiPositive⟩ := coarse_window_pos n
  refine ⟨k, b, fun i => (mul_pos (cert i).1 loPositive).trans_le (cert i).2.2.1, ?_⟩
  intro i j before
  have bridge : slope j * uniformHi n =
      (uniformHi n / uniformLo n) * (slope j * uniformLo n) := by
    field_simp [loPositive.ne']
  calc
    _ ≤ slope i * uniformHi n := (cert i).2.2.2
    _ ≤ slope j * uniformHi n := mul_le_mul_of_nonneg_right (mono before) hiPositive.le
    _ = _ := bridge
    _ ≤ _ := mul_le_mul_of_nonneg_left (cert j).2.2.1 (div_nonneg hiPositive.le loPositive.le)

end KiwiLean.R189.StableFiltration
