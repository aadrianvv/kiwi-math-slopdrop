import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Meromorphic.Divisor
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Tactic.FieldSimp

/-!
# R400: the pole order and signed residue of Goldberg's kernel

At a zero of a holomorphic function of order n, its logarithmic
derivative, multiplied by the local parameter, extends holomorphically
with value n. Applying this to f or f−1 gives the sign for
M = f'/(f(f−1)). The zero can have any finite positive multiplicity;
the meromorphic kernel has only a simple pole there.
-/

open Filter Set
open scoped Topology

namespace KiwiLean.R400

/-- Goldberg's kernel (M=f'/(f(f-1))). -/
noncomputable def goldbergKernel (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  deriv f z / (f z * (f z - 1))

theorem goldbergKernel_meromorphicAt {f : ℂ → ℂ} {a : ℂ}
    (analytic : AnalyticAt ℂ f a) : MeromorphicAt (goldbergKernel f) a :=
  analytic.deriv.meromorphicAt.div (analytic.mul (analytic.sub analyticAt_const)).meromorphicAt

/-- Outside the two fibers the literal quotient is holomorphic. -/
theorem goldbergKernel_analyticAt_of_ne_zero_one {f : ℂ → ℂ} {a : ℂ}
    (analytic : AnalyticAt ℂ f a) (neZero : f a ≠ 0) (neOne : f a ≠ 1) :
    AnalyticAt ℂ (goldbergKernel f) a :=
  analytic.deriv.div (analytic.mul (analytic.sub analyticAt_const))
    (mul_ne_zero neZero (sub_ne_zero.mpr neOne))

/-- Extract one nonzero analytic factor from the zero of order n. Upon
differentiating its product with (z−a)^n, the only singular term of the
logarithmic derivative is n/(z−a). -/
theorem exists_scaled_logDeriv_extension_at_order {g : ℂ → ℂ} {a : ℂ} {n : ℕ}
    (analytic : AnalyticAt ℂ g a) (order : analyticOrderAt g a = n) :
    ∃ extension : ℂ → ℂ, AnalyticAt ℂ extension a ∧ extension a = (n : ℂ) ∧
      (fun z => (z - a) * logDeriv g z) =ᶠ[𝓝[≠] a] extension := by
  obtain ⟨unit, unitAnalytic, unitNonzero, factor⟩ :=
    analytic.analyticOrderAt_eq_natCast.mp order
  let extension (z : ℂ) := (n : ℂ) + (z - a) * logDeriv unit z
  have shiftAt (z : ℂ) : AnalyticAt ℂ (fun w : ℂ => w - a) z :=
    analyticAt_id.sub analyticAt_const
  have logDerivUnit : AnalyticAt ℂ (logDeriv unit) a :=
    unitAnalytic.deriv.div unitAnalytic unitNonzero
  have extensionAnalytic : AnalyticAt ℂ extension a :=
    analyticAt_const.add ((shiftAt a).mul logDerivUnit)
  refine ⟨extension, extensionAnalytic, by simp [extension], ?_⟩
  have productEq : g =ᶠ[𝓝 a] fun z => (z - a) ^ n * unit z := by
    filter_upwards [factor] with z hz
    simpa only [smul_eq_mul] using hz
  have localLogDeriv := (logDeriv_congr_nhds productEq).filter_mono
    (show 𝓝[≠] a ≤ 𝓝 a from nhdsWithin_le_nhds)
  have nearNonzero : ∀ᶠ z in 𝓝[≠] a, unit z ≠ 0 :=
    ((unitAnalytic.continuousAt.ne_iff_eventually_ne continuousAt_const).mp
      unitNonzero).filter_mono nhdsWithin_le_nhds
  have punctured : ∀ᶠ z in 𝓝[≠] a, z ≠ a := self_mem_nhdsWithin
  have nearAnalytic : ∀ᶠ z in 𝓝[≠] a, AnalyticAt ℂ unit z :=
    unitAnalytic.eventually_analyticAt.filter_mono nhdsWithin_le_nhds
  filter_upwards [localLogDeriv, nearNonzero, nearAnalytic, punctured] with
    z logEq uNonzero uAnalytic nePoint
  have shiftNonzero : z - a ≠ 0 := sub_ne_zero.mpr nePoint
  have shiftLog : logDeriv (fun w : ℂ => w - a) z = 1 / (z - a) := by
    rw [logDeriv_apply, deriv_sub_const]
    simp
  change (z - a) * logDeriv g z = (n : ℂ) + (z - a) * logDeriv unit z
  have productLog : logDeriv (fun w : ℂ => (w - a) ^ n * unit w) z =
      logDeriv (fun w : ℂ => (w - a) ^ n) z + logDeriv unit z :=
    logDeriv_fun_mul (f := fun w : ℂ => (w - a) ^ n) (g := unit) z
      (pow_ne_zero n shiftNonzero) uNonzero ((shiftAt z).pow n).differentiableAt
      uAnalytic.differentiableAt
  have powerLog : logDeriv (fun w : ℂ => (w - a) ^ n) z =
      (n : ℂ) * logDeriv (fun w : ℂ => w - a) z :=
    logDeriv_fun_pow (f := fun w : ℂ => w - a) (shiftAt z).differentiableAt n
  rw [logEq, productLog, powerLog, shiftLog]
  field_simp [shiftNonzero]

private theorem poleOrder_and_residue_of_analytic_scaled {M extension : ℂ → ℂ} {a : ℂ}
    (meromorphic : MeromorphicAt M a) (extensionAnalytic : AnalyticAt ℂ extension a)
    (extensionNonzero : extension a ≠ 0)
    (near : (fun z => (z - a) * M z) =ᶠ[𝓝[≠] a] extension) :
    meromorphicOrderAt M a = (-1 : ℤ) ∧
      Tendsto (fun z => (z - a) * M z) (𝓝[≠] a) (𝓝 (extension a)) := by
  refine ⟨(meromorphicOrderAt_eq_int_iff meromorphic).2
    ⟨extension, extensionAnalytic, extensionNonzero, ?_⟩,
    (extensionAnalytic.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' near.symm⟩
  have punctured : ∀ᶠ z in 𝓝[≠] a, z ≠ a := self_mem_nhdsWithin
  filter_upwards [near, punctured] with z equation nePoint
  change (z - a) * M z = extension z at equation
  simp only [zpow_neg, zpow_one, smul_eq_mul]
  exact (eq_inv_mul_iff_mul_eq₀ (sub_ne_zero.mpr nePoint)).2 equation

/-- Transfer the signed residue from the logarithmic derivative of the
vanishing factor to the full kernel by dividing its analytic extension
by the other, nonvanishing factor. -/
private theorem poleOrder_and_residue_of_local_factors
    {M vanishing other : ℂ → ℂ} {a : ℂ} {n : ℕ}
    (meromorphic : MeromorphicAt M a)
    (vanishingAnalytic : AnalyticAt ℂ vanishing a)
    (vanishes : vanishing a = 0) (order : analyticOrderAt vanishing a = n)
    (otherAnalytic : AnalyticAt ℂ other a) (otherNonzero : other a ≠ 0)
    (kernel : M = fun z => logDeriv vanishing z / other z) :
    meromorphicOrderAt M a = (-1 : ℤ) ∧
      Tendsto (fun z => (z - a) * M z) (𝓝[≠] a) (𝓝 ((n : ℂ) / other a)) := by
  have nNonzero : n ≠ 0 := by
    intro nZero
    apply (vanishingAnalytic.analyticOrderAt_ne_zero.2 vanishes)
    simpa [nZero] using order
  obtain ⟨extension, extAnalytic, extValue, extEq⟩ :=
    exists_scaled_logDeriv_extension_at_order vanishingAnalytic order
  let scaled (z : ℂ) := extension z / other z
  have scaledAnalytic : AnalyticAt ℂ scaled a := extAnalytic.div otherAnalytic otherNonzero
  have scaledValue : scaled a = (n : ℂ) / other a := by simp [scaled, extValue]
  have scaledNonzero : scaled a ≠ 0 := by
    rw [scaledValue]
    exact div_ne_zero (Nat.cast_ne_zero.mpr nNonzero) otherNonzero
  have scaledEq : (fun z => (z - a) * M z) =ᶠ[𝓝[≠] a] scaled := by
    filter_upwards [extEq] with z hz
    change (z - a) * logDeriv vanishing z = extension z at hz
    rw [kernel]
    change (z - a) * (logDeriv vanishing z / other z) = extension z / other z
    rw [← mul_div_assoc, hz]
  simpa only [scaledValue] using
    poleOrder_and_residue_of_analytic_scaled meromorphic scaledAnalytic scaledNonzero scaledEq

/-- At an f=0 preimage of order n, M has a simple pole of residue −n.
The order of f is not required to be one. -/
theorem goldbergKernel_order_and_residue_at_zero {f : ℂ → ℂ} {a : ℂ} {n : ℕ}
    (analytic : AnalyticAt ℂ f a) (zero : f a = 0) (order : analyticOrderAt f a = n) :
    meromorphicOrderAt (goldbergKernel f) a = (-1 : ℤ) ∧
      Tendsto (fun z => (z - a) * goldbergKernel f z) (𝓝[≠] a) (𝓝 (-(n : ℂ))) := by
  have otherNonzero : f a - 1 ≠ 0 := by simp [zero]
  have factor : goldbergKernel f = fun z => logDeriv f z / (f z - 1) := by
    funext z
    simp [goldbergKernel, logDeriv_apply, div_div]
  simpa [zero, div_eq_mul_inv] using poleOrder_and_residue_of_local_factors
    (goldbergKernel_meromorphicAt analytic) analytic zero order (analytic.sub analyticAt_const)
    otherNonzero factor

/-- At an f=1 preimage of order n for f−1, M has a simple pole of residue +n. -/
theorem goldbergKernel_order_and_residue_at_one {f : ℂ → ℂ} {a : ℂ} {n : ℕ}
    (analytic : AnalyticAt ℂ f a) (one : f a = 1)
    (order : analyticOrderAt (fun z => f z - 1) a = n) :
    meromorphicOrderAt (goldbergKernel f) a = (-1 : ℤ) ∧
      Tendsto (fun z => (z - a) * goldbergKernel f z) (𝓝[≠] a) (𝓝 (n : ℂ)) := by
  have otherNonzero : f a ≠ 0 := by simp [one]
  have factor : goldbergKernel f = fun z => logDeriv (fun z => f z - 1) z / f z := by
    funext z
    simp [goldbergKernel, logDeriv_apply, deriv_sub_const, div_div,
      mul_comm (f z) (f z - 1)]
  have vanishes : f a - 1 = 0 := by simp [one]
  simpa [one] using poleOrder_and_residue_of_local_factors
    (goldbergKernel_meromorphicAt analytic) (analytic.sub analyticAt_const) vanishes order
    analytic otherNonzero factor

end KiwiLean.R400
