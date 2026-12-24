import KiwiLean.S0001.MeetingEndpoint
import KiwiLean.S0001.GridContinuous

/-! Aldous's meeting-time conjecture (1991), for every finite irreducible
continuous-time Markov chain. The continuous-time expectations here are
exact uniformized killed-chain survival sums, as established for the
constructed data by `AldousSetup.actual_hitting_series` and
`AldousSetup.actual_meeting_series`. The bound improves the manuscript's
160 to 40 by an ordered-level cut estimate. -/

open scoped BigOperators Matrix
open KiwiLean.S0001.Cut
namespace KiwiLean.S0001
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Actual stationary killed-collision principle, with no supplied conclusion
    or unproved analytic or probabilistic premise. -/
theorem stationaryKilledCollision : StationaryKilledCollision V :=
  Grid.stationary_killed_collision

/-- For every signed row-sum-zero irreducible generator on at least two
    states, construct its stationary data and its actual hitting/meeting
    solutions. Their respective maxima `S.H`, `Hs`, and `M` are attained and
    satisfy the sharper linear-state upper bound. -/
theorem aldous_nonreversible_meeting (Q : V → V → ℝ)
    (hQ : IsGenerator Q) (hi : PathIrreducible (jumpRates Q))
    (hn : 1 < Fintype.card V) :
    ∃ (S : AldousSetup Q) (Hs M : ℝ), (0 < Hs) ∧
      (∃ x y, Hs = S.hs y x) ∧ (∀ y x, S.hs y x ≤ Hs) ∧
      (∃ x : V×V, M = S.m x) ∧ (∀ x, S.m x ≤ M) ∧
      M ≤ 20 * Hs ∧ Hs ≤ 2 * ((Fintype.card V : ℝ)-1) * S.H ∧
      M ≤ 40 * ((Fintype.card V : ℝ)-1) * S.H ∧
      M ≤ 160 * ((Fintype.card V : ℝ)-1) * S.H := by
  obtain ⟨S⟩ := exists_aldous_setup Q hQ hi hn
  obtain ⟨Hs,M,hhp,hhs,hha,hms,hma,hmb,hhb,hb⟩ :=
    setup_exact_maxima_of_stationary_principle S stationaryKilledCollision
  refine ⟨S,Hs,M,hhp,hhs,hha,hms,hma,hmb,hhb,hb,?_⟩
  have hnR : (1:ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn.le
  have hnon := mul_nonneg (sub_nonneg.mpr hnR) S.H_pos.le
  linarith

end KiwiLean.S0001

#print axioms KiwiLean.S0001.stationaryKilledCollision
#print axioms KiwiLean.S0001.aldous_nonreversible_meeting
