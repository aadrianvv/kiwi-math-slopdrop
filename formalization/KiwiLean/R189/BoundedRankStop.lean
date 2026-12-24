import KiwiLean.R189.ShortestProjection
import KiwiLean.R189.CubeMinima
import KiwiLean.R189.SmallScaleGaussian
import KiwiLean.R189.MatchedRankInduction

/-!
# R189: the actual bounded-rank stopping basis

A shortest nonzero vector is primitive. The next intrinsic lattice is
its orthogonal projection; the preceding shortest vector can be
prepended to lifts of the projected basis. The norm floor of the dual
persists and the primal floor loses at most √3/2. This proves the
bounded-rank paragraph of PROOF.md §3 with its literal h₀ = 8192
constant. No stable filtration or reverse Minkowski is used here.
-/

noncomputable section

open Set Module MeasureTheory InnerProductSpace
open KiwiLean.R189.PrimitiveBasis KiwiLean.R189.MatchedProjection
open KiwiLean.R189.IntrinsicProjection KiwiLean.R189.GaussianMoment
open KiwiLean.R189.MatchedBasisSplice KiwiLean.R189.PeelGramSchmidt
open KiwiLean.R189.MatchedBasisGramSchmidt KiwiLean.R189.MatchedRankInduction
open KiwiLean.R189.ShortestProjection KiwiLean.R189.CubeMinima
open KiwiLean.R189.SmallScaleGaussian KiwiLean.R189.LatticeGaussianPoisson

namespace KiwiLean.R189.BoundedRankStop

universe u

/-- The per-projection loss in the lower length bound, with no change
to the dual norm floor. -/
def projectionFactor : ℝ := Real.sqrt 3 / 2

private theorem projectionFactor_nonneg : 0 ≤ projectionFactor :=
  div_nonneg (Real.sqrt_nonneg _) (by norm_num)

private theorem projectionFactor_le_one : projectionFactor ≤ 1 := by
  unfold projectionFactor
  exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr (by
    rw [one_mul]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- One-sided prepending: a shortest vector gives a primitive ℤ splice
and the entire tail retains the Gram–Schmidt lengths of its projection. -/
theorem exists_basis_shortest_step (L : Submodule ℤ E) [DiscreteTopology L]
    {v : L} (shortest : IsShortest v) {n : ℕ}
    (b : Basis (Fin n) ℤ (intrinsicProject L (v : E))) :
    ∃ c : Basis (Fin (n + 1)) ℤ L, gsLength c 0 = ‖(v : E)‖ ∧
      ∀ i : Fin n, gsLength c i.succ = gsLength b i := by
  have vNonzero := shortest.coe_ne_zero
  obtain ⟨c, cFirst, cLifts⟩ :=
    exists_basis_prepending_projected_lifts L vNonzero shortest.saturated b
  let plane := realNormalPlane (v : E)
  let next := intrinsicProject L (v : E)
  let g : Fin n → plane := fun i => (b i : plane)
  let f : Fin (n + 1) → E := fun i => (c i : E)
  have head : f 0 = (v : E) := congrArg (fun x : L => (x : E)) cFirst
  have lifts (i : Fin n) : transverseToPlane (v : E) vNonzero (f i.succ) = g i :=
    congrArg (fun x : next => (x : plane)) (cLifts i)
  refine ⟨c, ?_, ?_⟩
  · change ‖gramSchmidt ℝ f 0‖ = _
    rw [show (0 : Fin (n + 1)) = ⊥ from rfl, gramSchmidt_bot]
    exact congrArg norm head
  · intro i
    change ‖gramSchmidt ℝ f i.succ‖ = ‖gramSchmidt ℝ g i‖
    rw [gramSchmidt_succ_transverse f vNonzero head g lifts, Submodule.norm_coe]

/-- Genuine finite shortest-projection basis construction: with
initial primal floor a and a fixed positive dual floor b, the rank j
basis lengths lie in [α^(j−1)a, j/b]. Rank zero is an empty basis. -/
theorem exists_bounded_basis_of_norm_floors
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] {a b : ℝ}
    (aNonneg : 0 ≤ a) (bPositive : 0 < b)
    (primalFloor : ∀ x : L, x ≠ 0 → a ≤ ‖(x : E)‖)
    (dualFloor : ∀ y : integralDual L, y ≠ 0 → b ≤ ‖(y : E)‖) :
    HasBoundedGSBasis L (projectionFactor ^ (finrank ℝ E - 1) * a) ((finrank ℝ E : ℝ) / b) := by
  have iterate : ∀ k : ℕ, ∀ (F : Type u) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F],
      finrank ℝ F = k →
      ∀ (X : Submodule ℤ F) [DiscreteTopology X] [IsZLattice ℝ X] {a' : ℝ},
        0 ≤ a' → (∀ x : X, x ≠ 0 → a' ≤ ‖(x : F)‖) →
        (∀ y : integralDual X, y ≠ 0 → b ≤ ‖(y : F)‖) →
        HasBoundedGSBasis X (projectionFactor ^ (k - 1) * a') ((k : ℝ) / b) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro F _ _ _ _ _ rank X _ _ a' a'Nonneg lowerPrimal lowerDual
      by_cases rankZero : k = 0
      · let : Subsingleton F := (Module.finrank_zero_iff (R := ℝ)).mp (rank.trans rankZero)
        exact ⟨0, Basis.empty X, fun i => i.elim0⟩
      · have kPos : 0 < k := Nat.pos_of_ne_zero rankZero
        have rankPositive : 0 < finrank ℝ F := rank.symm ▸ kPos
        let : Nontrivial X := Module.nontrivial_of_finrank_pos
          ((ZLattice.rank ℝ X).symm ▸ rankPositive)
        obtain ⟨v, shortest⟩ := exists_isShortest X
        obtain ⟨z, zNonzero, zBound⟩ :=
          exists_short_vector_of_dual_norm_lower X rankPositive bPositive lowerDual
        have vLower := lowerPrimal v shortest.1
        have vUpper : ‖(v : F)‖ ≤ (k : ℝ) / b := (shortest.2 z zNonzero).trans (rank ▸ zBound)
        have vNonzero := shortest.coe_ne_zero
        let plane := realNormalPlane (v : F)
        let next := intrinsicProject X (v : F)
        let : MeasurableSpace plane := borel plane
        let : BorelSpace plane := ⟨rfl⟩
        let : DiscreteTopology next := intrinsicProject_discrete X v vNonzero
        let : IsZLattice ℝ next := intrinsicProject_isZLattice X v vNonzero
        have nextRank : finrank ℝ plane = k - 1 :=
          (realNormalPlane_finrank vNonzero).trans (congrArg (fun j : ℕ => j - 1) rank)
        have rankDrop : finrank ℝ plane < k := by omega
        have nextPrimal (x : next) (xNonzero : x ≠ 0) : projectionFactor * a' ≤ ‖(x : plane)‖ :=
          (mul_le_mul_of_nonneg_left vLower projectionFactor_nonneg).trans
            (projected_norm_lower shortest x xNonzero)
        have nextDual (y : integralDual next) (yNonzero : y ≠ 0) : b ≤ ‖(y : plane)‖ :=
          projected_dual_norm_lower vNonzero lowerDual y yNonzero
        obtain ⟨n, basisNext, lengthsNext⟩ := ih (finrank ℝ plane) rankDrop plane rfl next
          (mul_nonneg projectionFactor_nonneg a'Nonneg) nextPrimal nextDual
        obtain ⟨c, head, tail⟩ := exists_basis_shortest_step X shortest basisNext
        refine ⟨n + 1, c, ?_⟩
        intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · rw [head]
          refine ⟨?_, vUpper⟩
          have powerLe : projectionFactor ^ (k - 1) ≤ 1 :=
            pow_le_one₀ projectionFactor_nonneg projectionFactor_le_one
          exact (by simpa only [one_mul] using mul_le_mul_of_nonneg_right powerLe a'Nonneg :
            projectionFactor ^ (k - 1) * a' ≤ a').trans vLower
        · rw [tail]
          have rankOfBasis : finrank ℝ plane = n := by
            rw [← ZLattice.rank ℝ next, Module.finrank_eq_card_basis basisNext, Fintype.card_fin]
          have planePositive : 0 < finrank ℝ plane := by
            rw [rankOfBasis]
            exact Nat.zero_lt_of_lt j.isLt
          have exponent : (finrank ℝ plane - 1) + 1 = k - 1 := by omega
          have lowerEq : projectionFactor ^ (finrank ℝ plane - 1) * (projectionFactor * a') =
              projectionFactor ^ (k - 1) * a' := by
            rw [← mul_assoc, ← pow_succ, exponent]
          have dimLe : (finrank ℝ plane : ℝ) ≤ (k : ℝ) := by exact_mod_cast rankDrop.le
          exact ⟨lowerEq ▸ (lengthsNext j).1,
            (lengthsNext j).2.trans ((div_le_div_iff_of_pos_right bPositive).mpr dimLe)⟩
  exact iterate (finrank ℝ E) E rfl L aNonneg primalFloor dualFloor

/-- The common primal and dual length floor from θ_σ ≤ 2. -/
def gaussianNormFloor (σ : ℝ) : ℝ := σ * Real.sqrt (Real.log 2 / Real.pi)

theorem gaussianNormFloor_pos {σ : ℝ} (widthPositive : 0 < σ) : 0 < gaussianNormFloor σ :=
  mul_pos widthPositive (Real.sqrt_pos_of_pos (div_pos (Real.log_pos (by norm_num)) Real.pi_pos))

/-- Literal bounded-rank stop window: j ≤ 8193, initial floor
σ√(log 2/π), at most 8192 losses, and reciprocal upper constant
8193 divided by the same dual floor. Works also for the empty lattice. -/
theorem exists_bounded_basis_at_small_mass
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] {σ : ℝ}
    (rankSmall : finrank ℝ E < 8194) (widthPositive : 0 < σ)
    (primalMass : theta L σ 0 ≤ 2) (dualMass : theta (integralDual L) σ 0 ≤ 2) :
    HasBoundedGSBasis L (projectionFactor ^ 8192 * gaussianNormFloor σ)
      (8193 / gaussianNormFloor σ) := by
  let := integralDual_discrete L
  have floorPositive := gaussianNormFloor_pos widthPositive
  obtain ⟨n, c, bound⟩ := exists_bounded_basis_of_norm_floors L floorPositive.le floorPositive
    (fun x nonzero => nonzero_norm_lower_at_small_mass L widthPositive primalMass x nonzero)
    (fun y nonzero => nonzero_norm_lower_at_small_mass (integralDual L) widthPositive dualMass y nonzero)
  have rankLe : finrank ℝ E ≤ 8193 := by omega
  have expLe : finrank ℝ E - 1 ≤ 8192 := by omega
  have lowerWindow : projectionFactor ^ 8192 * gaussianNormFloor σ ≤
      projectionFactor ^ (finrank ℝ E - 1) * gaussianNormFloor σ :=
    by
      apply mul_le_mul_of_nonneg_right _ floorPositive.le
      rw [show (8192 : ℕ) = (finrank ℝ E - 1) + (8192 - (finrank ℝ E - 1)) by omega, pow_add]
      exact (mul_le_mul_of_nonneg_left (pow_le_one₀ projectionFactor_nonneg projectionFactor_le_one)
        (pow_nonneg projectionFactor_nonneg _)).trans_eq (mul_one _)
  have upperWindow : (finrank ℝ E : ℝ) / gaussianNormFloor σ ≤ 8193 / gaussianNormFloor σ :=
    (div_le_div_iff_of_pos_right floorPositive).mpr (by exact_mod_cast rankLe)
  exact ⟨n, c, fun i => ⟨lowerWindow.trans (bound i).1, (bound i).2.trans upperWindow⟩⟩

/-- The exact stopping window as an input to the matched large-rank
recursion. Its determinant and scale-ceiling hypotheses are not used
at a stop: the two Gaussian masses and positive width suffice. -/
theorem exists_bounded_basis_at_matched_stop
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] {σ : ℝ}
    (rankSmall : finrank ℝ E < 8194) (invariant : HasMatchedMassInvariant L σ) :
    HasBoundedGSBasis L (projectionFactor ^ 8192 * gaussianNormFloor σ)
      (8193 / gaussianNormFloor σ) := by
  obtain ⟨widthPositive, _, _, _, primalMass, dualMass⟩ := invariant
  exact exists_bounded_basis_at_small_mass L rankSmall widthPositive primalMass dualMass

end KiwiLean.R189.BoundedRankStop
