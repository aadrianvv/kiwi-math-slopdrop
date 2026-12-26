import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic

/-! Compact-end observations use all real frequencies. The integral by
parts has two terms, both linear in the exponential on the unit interval.
The Banach algebra exponential gives real analyticity in one step. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set Filter Real
open scoped unitInterval Topology

abbrev LaplaceDual := C(I,ℝ) →L[ℝ] ℝ

def laplaceCoordinate : C(I,ℝ) := ⟨fun x => -(x:ℝ),by fun_prop⟩

def laplaceKernel (w : ℝ) : C(I,ℝ) := NormedSpace.exp (w • laplaceCoordinate)

theorem laplaceKernel_apply (w : ℝ) (x : I) : laplaceKernel w x = exp (-w*(x:ℝ)) := by
  have E := NormedSpace.map_exp (ContinuousMap.evalAlgHom ℝ ℝ x)
    (ContinuousMap.evalCLM ℝ x).continuous (w • laplaceCoordinate)
  rw [← Real.exp_eq_exp_ℝ] at E
  exact E.trans (by simp [laplaceCoordinate])

theorem laplaceKernel_analytic (w : ℝ) : AnalyticAt ℝ laplaceKernel w := by
  exact (NormedSpace.exp_analytic (𝕂 := ℝ) (w • laplaceCoordinate)).comp (f := fun u : ℝ => u • laplaceCoordinate)
    ((analyticAt_id (𝕜 := ℝ) (z := w)).smul analyticAt_const)

theorem laplaceKernel_cont : Continuous laplaceKernel :=
  continuous_iff_continuousAt.mpr fun x => (laplaceKernel_analytic x).continuousAt

def laplaceRead (a b : LaplaceDual) : C(ℝ,ℝ) where
  toFun w := a (laplaceKernel w) + w * b (laplaceKernel w)
  continuous_toFun := (a.continuous.comp laplaceKernel_cont).add
    (continuous_id.mul (b.continuous.comp laplaceKernel_cont))

theorem laplaceRead_analytic (a b : LaplaceDual) :
    AnalyticOnNhd ℝ (laplaceRead a b) univ := by
  intro w _
  exact ((a.analyticAt _).comp (laplaceKernel_analytic w)).add
    (analyticAt_id.mul ((b.analyticAt _).comp (laplaceKernel_analytic w)))

theorem laplaceRead_unique {a b c d : LaplaceDual}
    (eq : ∀ w : ℝ, 0 < w → laplaceRead a b w = laplaceRead c d w) :
    laplaceRead a b = laplaceRead c d := by
  ext w
  exact (laplaceRead_analytic a b).eqOn_of_preconnected_of_eventuallyEq
    (laplaceRead_analytic c d) isPreconnected_univ (mem_univ 1)
    ((lt_mem_nhds zero_lt_one).mono eq) (mem_univ w)

#print axioms laplaceRead_unique
end KiwiLean.R033
