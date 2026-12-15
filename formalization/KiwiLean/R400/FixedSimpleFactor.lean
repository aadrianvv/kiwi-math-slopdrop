import KiwiLean.R400.PeriodicStripLog
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Tactic.NormNum

/-!
# Removing an actual simple zero and taking its leftover disk logarithm

At a simple zero a, the regular value of f/(z−a) is f'(a).
Analytic order gives its holomorphic extension, not only a formal
pointwise division. A nonvanishing leftover function on a disk admits
a global holomorphic logarithm by the exponential covering.
-/

namespace KiwiLean.R400.FixedSimpleFactor

open Set Metric Filter Complex
open scoped Topology
noncomputable section

def removeSimpleRoot (f : ℂ → ℂ) (a z : ℂ) : ℂ := by
  classical
  exact if z=a then deriv f a else f z/(z-a)

theorem removeSimpleRoot_at (f : ℂ → ℂ) (a : ℂ) :
    removeSimpleRoot f a a = deriv f a := by
  classical
  simp [removeSimpleRoot]

theorem removeSimpleRoot_away (f : ℂ → ℂ) {a z : ℂ} (hne : z ≠ a) :
    removeSimpleRoot f a z = f z/(z-a) := by
  classical
  simp [removeSimpleRoot, hne]

theorem eq_mul_removeSimpleRoot {f : ℂ → ℂ} {a : ℂ} (vanishes : f a=0) (z : ℂ) :
    f z = (z-a)*removeSimpleRoot f a z := by
  by_cases hz : z=a
  · simp [hz, vanishes]
  · rw [removeSimpleRoot_away f hz, mul_comm, div_mul_cancel₀ _ (sub_ne_zero.mpr hz)]

private theorem removeSimpleRoot_analytic_at_root {f : ℂ → ℂ} {a : ℂ}
    (analytic : AnalyticAt ℂ f a) (vanishes : f a=0) (simple : deriv f a ≠ 0) :
    AnalyticAt ℂ (removeSimpleRoot f a) a := by
  have ord := analytic.analyticOrderAt_eq_one_of_zero_deriv_ne_zero vanishes simple
  obtain ⟨g, ag, _, he⟩ := (analytic.analyticOrderAt_eq_natCast (n:=1)).1 ord
  have factor : f =ᶠ[nhds a] (fun z => (z-a)*g z) := by
    filter_upwards [he] with z hz
    simpa only [pow_one, smul_eq_mul] using hz
  have exactAt : deriv f a = g a := by
    rw [factor.deriv_eq]
    have d := ((hasDerivAt_id a).sub_const a).mul ag.differentiableAt.hasDerivAt
    change HasDerivAt (fun z : ℂ => (z-a)*g z) (1*g a + (a-a)*deriv g a) a at d
    simpa only [sub_self, one_mul, zero_mul, add_zero] using d.deriv
  apply ag.congr
  filter_upwards [factor] with z ez
  by_cases hz : z=a
  · subst z
    exact ((removeSimpleRoot_at f a).trans exactAt).symm
  · rw [removeSimpleRoot_away f hz, ez, mul_comm, mul_div_cancel_right₀ _ (sub_ne_zero.mpr hz)]

theorem removeSimpleRoot_analytic {f : ℂ → ℂ} {a : ℂ} {D : Set ℂ}
    (analytic : AnalyticOnNhd ℂ f D) (aIn : a ∈ D)
    (vanishes : f a=0) (simple : deriv f a ≠ 0) :
    AnalyticOnNhd ℂ (removeSimpleRoot f a) D := by
  intro z hz
  by_cases same : z=a
  · subst z
    exact removeSimpleRoot_analytic_at_root (analytic a aIn) vanishes simple
  have d : AnalyticAt ℂ (fun w => f w/(w-a)) z :=
    (analytic z hz).div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr same)
  apply d.congr
  have hneOpen : {w : ℂ | w ≠ a} ∈ nhds z := isOpen_ne.mem_nhds same
  filter_upwards [hneOpen] with w hw
  exact (removeSimpleRoot_away f hw).symm

theorem removeSimpleRoot_nonzero {f : ℂ → ℂ} {a z : ℂ}
    (simple : deriv f a ≠ 0) (nowhereElse : z ≠ a → f z ≠ 0) :
    removeSimpleRoot f a z ≠ 0 := by
  by_cases h : z=a
  · simpa only [h, removeSimpleRoot_at] using simple
  · rw [removeSimpleRoot_away f h]
    exact div_ne_zero (nowhereElse h) (sub_ne_zero.mpr h)

/-- Removing the factor at b leaves a different simple zero at c. -/
theorem removeSimpleRoot_preserves_simple {f : ℂ → ℂ} {b c : ℂ}
    (hc : AnalyticAt ℂ (removeSimpleRoot f b) c) (bc : c ≠ b)
    (zeroB : f b=0) (zeroC : f c=0) (simpleC : deriv f c ≠ 0) :
    removeSimpleRoot f b c = 0 ∧ deriv (removeSimpleRoot f b) c ≠ 0 := by
  have qZero : removeSimpleRoot f b c = 0 := by rw [removeSimpleRoot_away f bc, zeroC, zero_div]
  refine ⟨qZero, ?_⟩
  intro dZero
  apply simpleC
  have d := ((hasDerivAt_id c).sub_const b).mul hc.differentiableAt.hasDerivAt
  have global : f = fun z => (z-b)*removeSimpleRoot f b z := funext (eq_mul_removeSimpleRoot zeroB)
  rw [congrArg (fun g : ℂ → ℂ => deriv g c) global]
  change HasDerivAt (fun z : ℂ => (z-b)*removeSimpleRoot f b z)
    (1*removeSimpleRoot f b c+(c-b)*deriv (removeSimpleRoot f b) c) c at d
  simpa only [qZero, dZero, mul_zero, zero_add] using d.deriv

theorem exists_analytic_log_on_ball {R : ℝ} {A : ℂ → ℂ}
    (radius : 0 < R) (analytic : AnalyticOnNhd ℂ A (ball (0:ℂ) R))
    (nonzero : ∀ z ∈ ball (0:ℂ) R, A z ≠ 0) :
    ∃ L : ℂ → ℂ, AnalyticOnNhd ℂ L (ball (0:ℂ) R) ∧
      ∀ z ∈ ball (0:ℂ) R, Complex.exp (L z) = A z := by
  let ballD : Set ℂ := ball 0 R
  let _ : ContractibleSpace ballD :=
    (convex_ball (0:ℂ) R).contractibleSpace ⟨0, mem_ball_self radius⟩
  have simple : IsSimplyConnected ballD := by change SimplyConnectedSpace ballD; infer_instance
  have none : 0 ∉ A '' ballD := by
    rintro ⟨z, hz, vz⟩
    exact nonzero z hz vz
  obtain ⟨L, lc, el⟩ := Complex.exists_continuousOn_eqOn_exp_comp simple isOpen_ball
    analytic.continuousOn none
  exact ⟨L, analyticOnNhd_of_continuous_log_lift isOpen_ball analytic lc el, el⟩

end
end KiwiLean.R400.FixedSimpleFactor
