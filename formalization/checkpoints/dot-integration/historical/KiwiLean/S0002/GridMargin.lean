import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# S0002: rigorous margin from a finite net

The manuscript obtains a global lower bound from samples via Taylor's
Lagrange remainder at an actual extremum. This file checks that argument
with its exact factor 1/2, using the existing scalar Taylor theorem. The
inputs are a compact-domain function with attained absolute maximum and
minimum, a finite sample set, and short smooth parameter paths through
each point on the domain whose second derivatives are bounded by `48² U`.
The paths remain on the domain for all real parameter values, so extrema
are automatically stationary. The numerical mesh radius is the square
of `√2/(2*72)`, stated rationally. No grid arithmetic, trigonometric
Bernstein inequality, or geometry of the radial norm is assumed proved
here; these are the inputs to this bridge.
-/

set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0002.Margin
open Set Filter
open scoped Topology

/-- Taylor's remainder at a stationary point, with the sharp factor 1/2. -/
theorem stationary_bound (f : ℝ → ℝ) (t B : ℝ) (ht : 0 ≤ t)
    (hf : ContDiff ℝ 2 f) (h0 : deriv f 0 = 0)
    (hb : ∀ s ∈ Icc 0 t, |iteratedDeriv 2 f s| ≤ B) :
    |f t - f 0| ≤ B*t^2/2 := by
  by_cases h : t = 0
  · subst t
    simp
  have hn : (0:ℝ) ≠ t := Ne.symm h
  obtain ⟨s,hs,hh⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) hn hf.contDiffOn
  have hdw : iteratedDerivWithin 1 f (uIcc 0 t) 0 = 0 := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hn)
      (hf.of_succ.contDiffAt) (left_mem_uIcc),iteratedDeriv_one,h0]
  have he : taylorWithinEval f 1 (uIcc 0 t) 0 t = f 0 := by
    rw [show (1:ℕ) = 0+1 by rfl,taylorWithinEval_succ,taylor_within_zero_eval,hdw]
    simp
  rw [he] at hh
  have hs' : s ∈ Icc 0 t := by
    rw [uIoo_of_le ht] at hs
    exact Ioo_subset_Icc_self hs
  norm_num [Nat.factorial] at hh
  rw [hh,abs_div,abs_mul,abs_of_nonneg (sq_nonneg t),abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hb s hs') (sq_nonneg t)) (by norm_num)

/-- The rational square radius of the nearest grid normal. -/
def meshSq : ℝ := 1/(2*72^2)

def curvatureBound (U : ℝ) : ℝ := 48^2*U

private theorem at_extremum (f : ℝ → ℝ) (t U : ℝ) (ht : 0 ≤ t) (hU : 0 ≤ U)
    (hr : t^2 ≤ meshSq) (hf : ContDiff ℝ 2 f) (h0 : deriv f 0 = 0)
    (hb : ∀ s ∈ Icc 0 t, |iteratedDeriv 2 f s| ≤ curvatureBound U) :
    |f t-f 0| ≤ U/9 := by
  refine (stationary_bound f t (curvatureBound U) ht hf h0 hb).trans ?_
  have hm := mul_le_mul_of_nonneg_left hr (show 0 ≤ curvatureBound U from by unfold curvatureBound; positivity)
  unfold curvatureBound meshSq at *
  norm_num at hm ⊢
  linarith

/-- Abstract path data of the great-circle construction. In the actual
application the squared path length bound follows from the differential
of the normalized chart and rounding to the 72-grid. -/
structure NearSample {X : Type*} (q : X → ℝ) (S : Set X) (U : ℝ) (x : X) where
  sample : X
  found : sample ∈ S
  t : ℝ
  nonneg : 0 ≤ t
  radius : t^2 ≤ meshSq
  f : ℝ → ℝ
  smooth : ContDiff ℝ 2 f
  start : f 0 = q x
  finish : f t = q sample
  range : ∀ s, ∃ y, f s = q y
  second : ∀ s ∈ Icc 0 t, |iteratedDeriv 2 f s| ≤ curvatureBound U

namespace NearSample
variable {X : Type*} {q : X → ℝ} {S : Set X} {U : ℝ} {x : X} (A : NearSample q S U x)

/-- At a global maximum of q, the path derivative is zero because the
whole path stays in q's domain. -/
theorem stationary_max (hm : ∀ y, q y ≤ q x) : deriv A.f 0 = 0 := by
  apply IsLocalMax.deriv_eq_zero
  show ∀ᶠ s in 𝓝 (0:ℝ), A.f s ≤ A.f 0
  filter_upwards [] with s
  obtain ⟨y,hy⟩ := A.range s
  rw [A.start,hy]
  exact hm y

theorem stationary_min (hm : ∀ y, q x ≤ q y) : deriv A.f 0 = 0 := by
  apply IsLocalMin.deriv_eq_zero
  show ∀ᶠ s in 𝓝 (0:ℝ), A.f 0 ≤ A.f s
  filter_upwards [] with s
  obtain ⟨y,hy⟩ := A.range s
  rw [A.start,hy]
  exact hm y

theorem close (hU : 0 ≤ U) (h0 : deriv A.f 0 = 0) :
    |q A.sample - q x| ≤ U/9 := by
  rw [← A.finish,← A.start]
  exact at_extremum A.f A.t U A.nonneg hU A.radius A.smooth h0 A.second

end NearSample

/-- Section 3: using the maximum absolute value first, then the actual
minimum, closes both constants globally. The lower bound is independent
of any unverified extension of the finite certificate. -/
theorem global_margin {X : Type*} (q : X → ℝ) (S : Set X) (U : ℝ)
    (hU : ∀ x, |q x| ≤ U) (hx : ∃ a, |q a| = U) (hm : ∃ b, ∀ x, q b ≤ q x)
    (hs : ∀ x ∈ S, (1/4:ℝ) ≤ q x ∧ q x ≤ 3/2)
    (near : ∀ x, Nonempty (NearSample q S U x)) : U ≤ 27/16 ∧ ∀ x, 1/16 ≤ q x := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hm
  have hnon : 0 ≤ U := ha ▸ abs_nonneg (q a)
  obtain ⟨A⟩ := near a
  have sta : deriv A.f 0 = 0 := by
    rcases le_or_gt 0 (q a) with hpos|hneg
    · apply A.stationary_max
      intro y
      exact (le_abs_self _).trans ((hU y).trans_eq (ha.symm.trans (abs_of_nonneg hpos)))
    · have hq : -U = q a := by rw [← ha,abs_of_neg hneg]; ring
      apply A.stationary_min
      intro y
      rw [← hq]
      linarith [neg_abs_le (q y),hU y]
  have hc := A.close hnon sta
  have hsample : |q A.sample| ≤ 3/2 := by
    rcases hs A.sample A.found with ⟨hl,hu⟩
    rw [abs_of_nonneg (by linarith)]
    exact hu
  have hab : U ≤ |q A.sample| + U/9 := by
    calc
      U = |q a| := ha.symm
      _ = |q A.sample + -(q A.sample - q a)| := by congr 1; ring
      _ ≤ |q A.sample| + |-(q A.sample - q a)| := abs_add_le _ _
      _ ≤ |q A.sample| + U/9 := by rw [abs_neg]; linarith
  have hB : U ≤ 27/16 := by linarith
  refine ⟨hB,?_⟩
  obtain ⟨B⟩ := near b
  have hcb := B.close hnon (B.stationary_min hb)
  have hlb := (hs B.sample B.found).1
  intro x
  have hbb : 1/16 ≤ q b := by linarith [(abs_le.mp hcb).2]
  exact hbb.trans (hb x)

#print axioms stationary_bound
#print axioms global_margin
end KiwiLean.S0002.Margin
