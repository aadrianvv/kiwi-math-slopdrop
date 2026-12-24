import KiwiLean.R400.LaurentReadoutFromLift
import Init.Data.Range.Lemmas

/-!
# R400 §6: accepted case certifies every cell and both strict targets

The existing executable iterates over all 65 cells and carries the
componentwise maxima. The proof here reads its actual successful result:
it does not introduce a per-cell acceptance oracle or replay the
floating-point-free certificate in the kernel.
-/

set_option autoImplicit false

namespace KiwiLean.R400

private def cellStep (t k : ℕ) (acc : ℚ × ℚ) : Except String (ForInStep (ℚ × ℚ)) := do
  let (a, b) ← replayMajorantCell t k
  pure (.yield (max acc.1 a, max acc.2 b))

private theorem forCells_accepted (t : ℕ) (cells : List ℕ) (acc out : ℚ × ℚ)
    (accepted : forIn cells acc (cellStep t) = .ok out) :
    acc.1 ≤ out.1 ∧ acc.2 ≤ out.2 ∧
      ∀ k ∈ cells, ∃ result : ℚ × ℚ, replayMajorantCell t k = .ok result ∧
        result.1 ≤ out.1 ∧ result.2 ≤ out.2 := by
  induction cells generalizing acc with
  | nil =>
    rw [List.forIn_nil] at accepted
    change Except.ok acc = Except.ok out at accepted
    have eq : acc = out := Except.ok.inj accepted
    subst out
    simp
  | cons first rest ih =>
    rw [List.forIn_cons] at accepted
    cases run : replayMajorantCell t first with
    | error message =>
      unfold cellStep at accepted
      rw [run] at accepted
      change Except.error message = Except.ok out at accepted
      contradiction
    | ok f =>
      rcases f with ⟨x, y⟩
      unfold cellStep at accepted
      rw [run] at accepted
      change forIn rest (max acc.1 x, max acc.2 y) (cellStep t) = .ok out at accepted
      have row := accepted
      obtain ⟨maxFst, maxSnd, checked⟩ := ih _ row
      refine ⟨(le_max_left _ _).trans maxFst, (le_max_left _ _).trans maxSnd, ?_⟩
      intro k belongs
      rcases List.mem_cons.mp belongs with same | other
      · subst k
        exact ⟨(x, y), run, (le_max_right _ _).trans maxFst, (le_max_right _ _).trans maxSnd⟩
      · exact checked k other

private def cellFinish (t : ℕ) (state : ℚ × ℚ) : Except String (ℕ × ℕ) := do
  let firstTarget := if t = 1 then (21 : ℚ) / 100 else 54 / 100
  if ¬(state.1 < firstTarget ∧ state.2 < 25 / 1000) then throw "terminal cap failed"
  return (((10 ^ 6 : ℚ) * state.1).ceil.toNat, ((10 ^ 6 : ℚ) * state.2).ceil.toNat)

private theorem certifyMajorantCase_as_list (t : ℕ) :
    certifyMajorantCase t =
      (forIn (List.range 65) ((0 : ℚ), (0 : ℚ)) (cellStep t) >>= cellFinish t) := by
  change (forIn ([:65] : Std.Legacy.Range) ((0 : ℚ), (0 : ℚ)) (cellStep t) >>= cellFinish t) =
    (forIn (List.range 65) (0, 0) (cellStep t) >>= cellFinish t)
  rw [Std.Legacy.Range.forIn_eq_forIn_range', List.range_eq_range']
  rfl

/-- A successful global case certifies every cell and the two *strict*
targets before the output is rounded to millionths. -/
theorem certifiedMajorantCase_every_cell {t : ℕ} {output : ℕ × ℕ}
    (accepted : certifyMajorantCase t = .ok output) (k : ℕ) (fit : k < 65) :
    ∃ result : ℚ × ℚ, replayMajorantCell t k = .ok result ∧
      result.1 < (if t = 1 then (21 : ℚ) / 100 else 54 / 100) ∧
      result.2 < (25 : ℚ) / 1000 := by
  rw [certifyMajorantCase_as_list] at accepted
  cases all : forIn (List.range 65) ((0 : ℚ), (0 : ℚ)) (cellStep t) with
  | error message =>
    rw [all] at accepted
    change Except.error message = Except.ok output at accepted
    contradiction
  | ok out =>
    rw [all] at accepted
    change cellFinish t out = .ok output at accepted
    have limits :
        out.1 < (if t = 1 then (21 : ℚ) / 100 else 54 / 100) ∧ out.2 < (25 : ℚ) / 1000 := by
      by_cases passes : out.1 < (if t = 1 then (21 : ℚ) / 100 else 54 / 100) ∧ out.2 < (25 : ℚ) / 1000
      · exact passes
      · simp only [cellFinish, passes] at accepted
        contradiction
    obtain ⟨_, _, checked⟩ := forCells_accepted t (List.range 65) (0, 0) out all
    obtain ⟨result, run, f, s⟩ := checked k (List.mem_range.mpr fit)
    exact ⟨result, run, f.trans_lt limits.1, s.trans_lt limits.2⟩

namespace LaurentCauchy

open ENNReal
open StripFourier (period coefficient)

/-- Real comparison transfers strictness because both target constants
are positive. -/
private theorem boundRat_strict {x y : ℚ} (pos : 0 < y) (less : x < y) :
    boundRat x < boundRat y := by
  unfold boundRat
  exact (ENNReal.ofReal_lt_ofReal_iff (by exact_mod_cast pos)).mpr (by exact_mod_cast less)

/-- The actual inequalities (7) from one accepted aggregate certificate
and the genuine lifted analytic functions used in the original proof.
Neither separate cell success nor the strict output cutoffs are supplied
as hypotheses. -/
theorem actual_lift_has_weighted_bounds
    (t : ℕ) {caseOutput : ℕ × ℕ} (caseAccepted : certifyMajorantCase t = .ok caseOutput) {ell : ℝ} (ellNonneg : 0 ≤ ell) (ellValue : Real.cosh ell = 5)
    (phi H D : ℂ → ℂ)
    (phiAnalytic : AnalyticOnNhd ℂ phi (logStrip sourceHalfWidth))
    (phiPitch : ∀ z ∈ logStrip sourceHalfWidth, phi (z + (period : ℂ) * Complex.I) =
      phi z + (period : ℂ) * Complex.I)
    (phiTarget : ∀ z ∈ logStrip sourceHalfWidth, |(phi z).re| < targetHalfWidth ell)
    (hAnalytic : AnalyticOnNhd ℂ H (logStrip (targetHalfWidth ell)))
    (hPeriodic : ∀ z ∈ logStrip (targetHalfWidth ell), H (z + (period : ℂ) * Complex.I) = H z)
    (dHolo : DifferentiableOn ℂ D StripFourier.closedStrip)
    (dPeriodic : StripFourier.VerticallyPeriodic D) (pointwise : StripFourier.PointwiseStripBound D)
    (agrees : StripFourier.AgreesWithReplaySamples D t ell)
    (modes : ∀ n : ℤ, n ≠ 0 → coefficient D n = (n : ℂ) * coefficient H n)
    (lengthAccepted : IntervalReplay.checkLengthBracket = .ok true)
    {boxes : List IntervalReplay.Rectangle} (tableAccepted : FourierCheck.checkFourierCase t = .ok boxes) :
    let offset := liftMeanOffset phi
    let p := normalizedLiftPerturbation phi
    let rho := ENNReal.ofReal (Real.exp (-sourceHalfWidth))
    let gamma (n : ℕ) := ‖coefficient (composedPeriodicLog offset p H (-(t : ℤ))) n‖ₑ
    rho * gamma 1 < boundRat (if t = 1 then (21 : ℚ) / 100 else 54 / 100) ∧
      (∑' i : ℕ, rho ^ (i + 2) * gamma (i + 2)) < boundRat (25 / 1000) := by
  intro offset p rho gamma
  have runs (k : ℕ) (fit : k < 65) : ∃ result : ℚ × ℚ, replayMajorantCell t k = .ok result := by
    obtain ⟨result, run, _, _⟩ := certifiedMajorantCase_every_cell caseAccepted k fit
    exact ⟨result, run⟩
  obtain ⟨k, fit, result, run, first, tail⟩ :=
    replayMajorant_from_actual_lift t ellNonneg ellValue phi H D phiAnalytic phiPitch phiTarget
      hAnalytic hPeriodic dHolo dPeriodic pointwise agrees modes lengthAccepted tableAccepted runs
  obtain ⟨exactResult, exactRun, firstStrict, tailStrict⟩ :=
    certifiedMajorantCase_every_cell caseAccepted k fit
  have same : result = exactResult := Except.ok.inj (run.symm.trans exactRun)
  subst exactResult
  have firstPos : (0 : ℚ) < if t = 1 then 21 / 100 else 54 / 100 := by split <;> norm_num
  exact ⟨first.trans_lt (boundRat_strict firstPos firstStrict),
    tail.trans_lt (boundRat_strict (by norm_num) tailStrict)⟩

end LaurentCauchy

end KiwiLean.R400
