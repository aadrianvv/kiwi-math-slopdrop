import KiwiLean.R549.ResidualInduction
import KiwiLean.R549.EnvelopeStep
import KiwiLean.R549.EnvelopeNegative

/-!
# Kahn's fixed-size bound: the actual envelope gives the upper bound

This module discharges the envelope contract with the concrete interpolation
proofs. The extremal construction and equality characterization are separate.
-/

open scoped Polynomial
open Polynomial

namespace KiwiLean.R549

/-- All entries are supplied by the actual rational hinge envelope. -/
theorem concreteEnvelopeFacts {d : ℕ} (positive : 0 < d) :
    EnvelopeFacts d (envelope d) where
  constant_coeff := envelope_coeff_zero d
  base_coeff := envelope_base_coeff positive
  negative_coeff hm x hlo hhi t := by
    simpa only [u] using negativeEnvelopeDomination positive hm x hlo hhi t
  monotone_coeff := by
    intro m hm a b _alo ab _bhi t
    exact envelope_mono (a := a) (b := b) positive hm ab t
  chord_coeff hm x ell _ _ h0 h1 t := chordEnvelope positive hm x ell h0 h1 t
  one_step_coeff := by
    intro m hm x hx hxm t
    exact oneStepEnvelope (x := x) positive hm hx hxm t
  lattice_endpoint j := by
    simpa only [block, u] using envelope_untouched_blocks positive j

/-- Kahn's fixed-size independent-set bound, coefficientwise, for every
finite simple regular graph whose order is divisible by `2*d`. -/
theorem kahn_fixed_size_independent_sets
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {d : ℕ} (positive : 0 < d) (regular : G.IsRegularOfDegree d)
    (divisible : 2 * d ∣ Fintype.card V) (t : ℕ) :
    (independentSetCount G t : ℚ) ≤
      (((2 : ℚ[X]) * (1 + X) ^ d - 1) ^ (Fintype.card V / (2 * d))).coeff t :=
  fixed_size_independent_sets_le_of_envelope G positive regular divisible
    (concreteEnvelopeFacts positive) t

end KiwiLean.R549
