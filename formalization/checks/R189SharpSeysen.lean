import KiwiLean.R189.SeysenFromLRR
import Lean.Util.FoldConsts
import Mathlib.Tactic.FieldSimp

/-! Exact unconditional statement, actual provider, and proof-use checks for
the two bounds in SMALL-PEELS.md. This is an opt-in checker. -/

open Lean Module
open KiwiLean.R189.LatticeGaussianPoisson
open KiwiLean.R189.LRRProofInterface
open KiwiLean.R189.SeysenFromLRR

universe u

private def EpsilonStatement : Prop :=
  ∀ {ε : ℝ}, 0 < ε →
    ∃ C : ℝ, 0 < C ∧
      ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
        (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L], 0 < finrank ℝ E →
        ∃ b : Basis (Fin (finrank ℝ E)) ℤ L, ∀ i,
          ‖(b i : E)‖ * ‖dualAmbientBasis b i‖ ≤ C * (finrank ℝ E : ℝ) ^ (16 + ε)

private def FixedBetaStatement : Prop :=
  ∀ {β : ℝ}, 0 < β → β ≤ 1 / 10 →
    ∃ C : ℝ, 0 < C ∧
      ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
        (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L], 0 < finrank ℝ E →
        ∃ b : Basis (Fin (finrank ℝ E)) ℤ L, ∀ i,
          ‖(b i : E)‖ * ‖dualAmbientBasis b i‖ ≤
            C * (finrank ℝ E : ℝ) ^ (16 + 4 * β) *
              (Real.log ((finrank ℝ E : ℝ) + 2)) ^ (2 + 2 / β)

example : DonorGaussianBound := @QL.ReverseMinkowski.gaussianMass_le
example : EpsilonStatement.{u} := @sharp_polynomial_seysen.{u}
example : FixedBetaStatement.{u} := @sharp_polylog_seysen.{u}

-- The display in the manuscript writes the logarithmic exponent as 2(1+β)/β.
example {β : ℝ} (hβ : 0 < β) (βLe : β ≤ 1 / 10) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
        (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L], 0 < finrank ℝ E →
        ∃ b : Basis (Fin (finrank ℝ E)) ℤ L, ∀ i,
          ‖(b i : E)‖ * ‖dualAmbientBasis b i‖ ≤
            C * (finrank ℝ E : ℝ) ^ (16 + 4 * β) *
              (Real.log ((finrank ℝ E : ℝ) + 2)) ^ (2 * (1 + β) / β) := by
  have exponent : 2 * (1 + β) / β = 2 + 2 / β := by
    field_simp [ne_of_gt hβ]
    exact add_comm 1 β
  simpa only [exponent] using (@sharp_polylog_seysen.{u} β hβ βLe)

-- Check the defining module and the proof body, not just import reachability.
run_cmd do
  let env ← getEnv
  let declarations : Array (Name × Name) := #[
    (``QL.ReverseMinkowski.gaussianMass_le, `QL.Lattice.ReverseMinkowski.Bound),
    (``KiwiLean.R189.LRRProofInterface.unit_supplier_of_authentic_donor,
      `KiwiLean.R189.LRRProofInterface),
    (``KiwiLean.R189.SeysenFromLRR.exact_lrr_gaussian_bound, `KiwiLean.R189.SeysenFromLRR),
    (``KiwiLean.R189.SeysenFromLRR.sharp_polynomial_seysen, `KiwiLean.R189.SeysenFromLRR),
    (``KiwiLean.R189.SeysenFromLRR.sharp_polylog_seysen, `KiwiLean.R189.SeysenFromLRR)]
  let standard := #[`propext, `Classical.choice, `Quot.sound]
  for (decl, owner) in declarations do
    let some idx := env.getModuleIdxFor? decl
      | throwError "not an imported theorem: {decl}"
    unless env.allImportedModuleNames[idx.toNat]? == some owner do
      throwError "unexpected module owner for {decl}, expected {owner}"
    for axiomName in (← collectAxioms decl) do
      unless standard.contains axiomName do
        throwError "unexpected axiom {axiomName} in {decl}"
  let edges : Array (Name × Name) := #[
    (``KiwiLean.R189.SeysenFromLRR.exact_lrr_gaussian_bound, ``QL.ReverseMinkowski.gaussianMass_le),
    (``KiwiLean.R189.LRRProofInterface.unit_supplier_of_authentic_donor,
      ``KiwiLean.R189.LRRProofInterface.coordinate_supplier_of_authentic_donor),
    (``KiwiLean.R189.LRRProofInterface.unit_supplier_of_authentic_donor,
      ``KiwiLean.R189.ReverseMinkowskiSupplierContract.unitSupplier_of_coordinate_stronger),
    (``KiwiLean.R189.SeysenFromLRR.sharp_polynomial_seysen,
      ``KiwiLean.R189.SeysenFromLRR.exact_lrr_gaussian_bound),
    (``KiwiLean.R189.SeysenFromLRR.sharp_polynomial_seysen,
      ``KiwiLean.R189.LRRProofInterface.unit_supplier_of_authentic_donor),
    (``KiwiLean.R189.SeysenFromLRR.sharp_polynomial_seysen,
      ``KiwiLean.R189.SharpReverseMinkowskiEndpoint.sharp_polynomial_seysen_of_unit_reverse_minkowski),
    (``KiwiLean.R189.SeysenFromLRR.sharp_polylog_seysen,
      ``KiwiLean.R189.SeysenFromLRR.exact_lrr_gaussian_bound),
    (``KiwiLean.R189.SeysenFromLRR.sharp_polylog_seysen,
      ``KiwiLean.R189.LRRProofInterface.unit_supplier_of_authentic_donor),
    (``KiwiLean.R189.SeysenFromLRR.sharp_polylog_seysen,
      ``KiwiLean.R189.SharpReverseMinkowskiEndpoint.sharp_polylog_seysen_of_unit_reverse_minkowski)]
  for (decl, used) in edges do
    let info ← getConstInfo decl
    let some proof := info.value? (allowOpaque := true)
      | throwError "no proof body for {decl}"
    unless proof.getUsedConstantsAsSet.contains used do
      throwError "{decl} does not use {used}"
  logInfo s!"Verified {declarations.size} imported owners and axiom lists, and {edges.size} proof-use edges."

#print axioms QL.ReverseMinkowski.gaussianMass_le
#print axioms KiwiLean.R189.LRRProofInterface.unit_supplier_of_authentic_donor
#print axioms KiwiLean.R189.SeysenFromLRR.exact_lrr_gaussian_bound
#print axioms KiwiLean.R189.SeysenFromLRR.sharp_polynomial_seysen
#print axioms KiwiLean.R189.SeysenFromLRR.sharp_polylog_seysen
