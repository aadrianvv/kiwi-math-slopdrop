import KiwiLean.R400.GoldbergKernelResidues
import Mathlib.Analysis.Calculus.MeanValue

/-!
# R400: the divisor and signed residues of the concrete kernel

On a connected open domain, nonconstancy of the holomorphic function
rules out a locally constant fiber and a locally zero derivative. The
kernel therefore has finite meromorphic order everywhere. The only
poles are the marked fibers, where the actual signed multiplicities
are those from the local proof.
-/

open Filter Set
open scoped Topology

namespace KiwiLean.R400

/-- The residue convention: negative at zero, positive at one. -/
noncomputable def goldbergSignedMultiplicity (f : ℂ → ℂ) (a : ℂ) : ℤ := by
  classical
  exact if f a = 0 then -(analyticOrderNatAt f a : ℤ)
    else (analyticOrderNatAt (fun z => f z - 1) a : ℤ)

private theorem eventually_nonzero_of_finite_analytic_order {g : ℂ → ℂ} {a : ℂ}
    (analytic : AnalyticAt ℂ g a) (finite : analyticOrderAt g a ≠ ⊤) :
    ∀ᶠ z in 𝓝[≠] a, g z ≠ 0 :=
  analytic.eventually_eq_zero_or_eventually_ne_zero.resolve_left
    (fun locallyZero => finite (analyticOrderAt_eq_top.mpr locallyZero))

/-- Nonconstancy on the connected domain rules out infinite order not
only for both fibers but also for the quotient kernel itself. -/
theorem goldbergKernel_finite_orders_of_nonconstant {U : Set ℂ} {f : ℂ → ℂ}
    (openSet : IsOpen U) (preconnected : IsPreconnected U) (analytic : AnalyticOnNhd ℂ f U)
    (nonconstant : ∃ x ∈ U, ∃ y ∈ U, f x ≠ f y) {a : ℂ} (aIn : a ∈ U) :
    (∀ c : ℂ, analyticOrderAt (fun z => f z - c) a ≠ ⊤) ∧
      meromorphicOrderAt (goldbergKernel f) a ≠ ⊤ := by
  obtain ⟨x, xIn, y, yIn, differ⟩ := nonconstant
  have fiberFinite (c : ℂ) : analyticOrderAt (fun z => f z - c) a ≠ ⊤ := by
    intro infinite
    have fiberAnalytic : AnalyticOnNhd ℂ (fun z => f z - c) U :=
      fun z zIn => (analytic z zIn).sub analyticAt_const
    have localZero : (fun z => f z - c) =ᶠ[𝓝 a] (0 : ℂ → ℂ) :=
      analyticOrderAt_eq_top.mp infinite
    have wholeZero := fiberAnalytic.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      preconnected aIn localZero
    exact differ ((sub_eq_zero.mp (wholeZero xIn)).trans (sub_eq_zero.mp (wholeZero yIn)).symm)
  have derivativeAnalytic (z : ℂ) (zIn : z ∈ U) : AnalyticAt ℂ (deriv f) z :=
    (analytic z zIn).deriv
  have derivativeFinite : analyticOrderAt (deriv f) a ≠ ⊤ := by
    intro infinite
    have localZero : deriv f =ᶠ[𝓝 a] (0 : ℂ → ℂ) := analyticOrderAt_eq_top.mp infinite
    have wholeZero := (show AnalyticOnNhd ℂ (deriv f) U from derivativeAnalytic)
      |>.eqOn_zero_of_preconnected_of_eventuallyEq_zero preconnected aIn localZero
    exact differ (openSet.is_const_of_deriv_eq_zero preconnected
      analytic.differentiableOn wholeZero xIn yIn)
  refine ⟨fiberFinite, (meromorphicOrderAt_ne_top_iff_eventually_ne_zero
    (goldbergKernel_meromorphicAt (analytic a aIn))).2 ?_⟩
  have fFinite : analyticOrderAt f a ≠ ⊤ := by simpa only [sub_zero] using fiberFinite 0
  filter_upwards [eventually_nonzero_of_finite_analytic_order (analytic a aIn) fFinite,
    eventually_nonzero_of_finite_analytic_order
      ((analytic a aIn).sub analyticAt_const) (fiberFinite 1),
    eventually_nonzero_of_finite_analytic_order (derivativeAnalytic a aIn) derivativeFinite] with
    z fNonzero fSubNonzero derivNonzero
  exact div_ne_zero derivNonzero (mul_ne_zero fNonzero fSubNonzero)

/-- The marked-point input for the actual nodal factorization. Away from
the marked fibers the literal representative is analytic, so its
divisor is nonnegative there. The output includes the same signed
residue limit at every marked point. -/
theorem goldbergKernel_divisor_data {U : Set ℂ} {f : ℂ → ℂ}
    (openSet : IsOpen U) (preconnected : IsPreconnected U) (analytic : AnalyticOnNhd ℂ f U)
    (nonconstant : ∃ x ∈ U, ∃ y ∈ U, f x ≠ f y) (marks : Finset ℂ)
    (marksExactly : ∀ a, a ∈ marks ↔ a ∈ U ∧ (f a = 0 ∨ f a = 1)) :
    MeromorphicOn (goldbergKernel f) U ∧
    (∀ a : U, meromorphicOrderAt (goldbergKernel f) a ≠ ⊤) ∧
    (∀ a ∈ marks, MeromorphicOn.divisor (goldbergKernel f) U a = -1) ∧
    (∀ a ∉ marks, 0 ≤ MeromorphicOn.divisor (goldbergKernel f) U a) ∧
    ∀ a ∈ marks, Tendsto (fun z => (z - a) * goldbergKernel f z) (𝓝[≠] a)
      (𝓝 (goldbergSignedMultiplicity f a : ℂ)) := by
  have meromorphic : MeromorphicOn (goldbergKernel f) U :=
    fun z zIn => goldbergKernel_meromorphicAt (analytic z zIn)
  have finiteAt (z : ℂ) (zIn : z ∈ U) :=
    goldbergKernel_finite_orders_of_nonconstant openSet preconnected analytic nonconstant zIn
  have atMark (a : ℂ) (marked : a ∈ marks) :
      meromorphicOrderAt (goldbergKernel f) a = (-1 : ℤ) ∧
      Tendsto (fun z => (z - a) * goldbergKernel f z) (𝓝[≠] a)
        (𝓝 (goldbergSignedMultiplicity f a : ℂ)) := by
    obtain ⟨aIn, value⟩ := (marksExactly a).1 marked
    rcases value with zero | one
    · have orderFinite : analyticOrderAt f a ≠ ⊤ := by
        simpa only [sub_zero] using (finiteAt a aIn).1 0
      simpa [goldbergSignedMultiplicity, zero] using
        goldbergKernel_order_and_residue_at_zero (analytic a aIn) zero
          (Nat.cast_analyticOrderNatAt orderFinite).symm
    · simpa [goldbergSignedMultiplicity, one] using
        goldbergKernel_order_and_residue_at_one (analytic a aIn) one
          (Nat.cast_analyticOrderNatAt ((finiteAt a aIn).1 1)).symm
  refine ⟨meromorphic, fun a => (finiteAt _ a.property).2, ?_, ?_,
    fun a marked => (atMark a marked).2⟩
  · intro a marked
    rw [MeromorphicOn.divisor_apply meromorphic ((marksExactly a).1 marked).1,
      (atMark a marked).1]
    simp
  · intro a unmarked
    by_cases aIn : a ∈ U
    · have avoids : ¬ (f a = 0 ∨ f a = 1) := fun hit =>
        unmarked ((marksExactly a).2 ⟨aIn, hit⟩)
      have analyticM := goldbergKernel_analyticAt_of_ne_zero_one (analytic a aIn)
        (fun zero => avoids (.inl zero)) (fun one => avoids (.inr one))
      rw [MeromorphicOn.divisor_apply meromorphic aIn, WithTop.untop₀_nonneg]
      exact analyticM.meromorphicOrderAt_nonneg
    · simp [aIn]

/-- Compactness supplies the finite divisor on an open disk if the
holomorphic function is defined on a neighborhood of the closed disk. -/
theorem goldbergKernel_divisor_support_finite_on_disk {f : ℂ → ℂ} (center : ℂ) (radius : ℝ)
    (analytic : AnalyticOnNhd ℂ f (Metric.closedBall center radius)) :
    (MeromorphicOn.divisor (goldbergKernel f) (Metric.ball center radius)).support.Finite := by
  have meromorphic : MeromorphicOn (goldbergKernel f) (Metric.closedBall center radius) :=
    fun z zIn => goldbergKernel_meromorphicAt (analytic z zIn)
  exact meromorphic.divisor_ball_support_finite

end KiwiLean.R400
