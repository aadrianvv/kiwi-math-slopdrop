import KiwiLean.P5e.SpectralDiff
import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-! Twice differentiating the Haar average with rotations of both
vector arguments of the second differential. -/
namespace KiwiLean.P5e.Cone.Caps
open MeasureTheory Metric Set Filter
open scoped Topology ContDiff
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → ℝ} {z : E} {r : ℝ}

def orbitA (f : E → ℝ) (z x : E) (T : HaarGroup E) := f (z + T.val x)

def orbitB (f : E → ℝ) (z x : E) (T : HaarGroup E) :=
  (fderiv ℝ f (z + T.val x)).comp T.val

def orbitC (f : E → ℝ) (z x : E) (T : HaarGroup E) :=
  ((ContinuousLinearMap.compL ℝ E E ℝ).flip T.val).comp
    ((fderiv ℝ (fderiv ℝ f) (z + T.val x)).comp T.val)

theorem rot_ball {x : E} (hx : x ∈ ball (0:E) r) (z : E) (T : HaarGroup E) :
    z + T.val x ∈ ball z r := by
  simpa only [mem_ball,dist_eq_norm,add_sub_cancel_left,Unitary.norm_map,sub_zero] using hx

theorem orbitA_on (hf : Continuous f) : FieldOn (orbitA f z) (ball (0:E) r) := by
  intro x _ T
  unfold Function.uncurry orbitA
  fun_prop

variable (hf : ContDiffOn ℝ 2 f (ball z r))
include hf

omit [FiniteDimensional ℝ E] in
private theorem diff_one : ContDiffOn ℝ 1 (fderiv ℝ f) (ball z r) :=
  hf.fderiv_of_isOpen isOpen_ball (le_of_eq one_add_one_eq_two)

theorem orbitB_on : FieldOn (orbitB f z) (ball (0:E) r) := by
  intro x hx T
  have hh := (diff_one hf).continuousOn.continuousAt
    (isOpen_ball.mem_nhds (rot_ball hx z T))
  exact (ContinuousAt.comp (f := fun p : E × HaarGroup E ↦ z + p.2.val p.1)
    (x := (x,T)) hh (by fun_prop)).clm_comp
      (show ContinuousAt (fun p : E × HaarGroup E ↦ p.2.val) (x,T) by fun_prop)

theorem orbitC_on : FieldOn (orbitC f z) (ball (0:E) r) := by
  intro x hx T
  have hh := ((diff_one hf).continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).continuousAt
    (isOpen_ball.mem_nhds (rot_ball hx z T))
  have hv : ContinuousAt (fun p : E × HaarGroup E ↦ p.2.val) (x,T) := by fun_prop
  have hu := (ContinuousAt.comp (f := fun p : E × HaarGroup E ↦ z + p.2.val p.1)
    (x := (x,T)) hh (by fun_prop)).clm_comp hv
  exact ((ContinuousLinearMap.compL ℝ E E ℝ).flip.continuous.continuousAt.comp hv).clm_comp hu

theorem orbitA_diff (x : E) (hx : x ∈ ball (0:E) r) (T : HaarGroup E) :
    HasFDerivAt (fun y ↦ orbitA f z y T) (orbitB f z x T) x := by
  have hd := (hf.contDiffAt (isOpen_ball.mem_nhds (rot_ball hx z T))).differentiableAt two_ne_zero
  exact hd.hasFDerivAt.comp x (T.val.hasFDerivAt.const_add z)

theorem orbitB_diff (x : E) (hx : x ∈ ball (0:E) r) (T : HaarGroup E) :
    HasFDerivAt (fun y ↦ orbitB f z y T) (orbitC f z x T) x := by
  have hd := ((diff_one hf).contDiffAt (isOpen_ball.mem_nhds
    (rot_ball hx z T))).differentiableAt_one
  exact ((ContinuousLinearMap.compL ℝ E E ℝ).flip T.val).hasFDerivAt.comp x
    (hd.hasFDerivAt.comp x (T.val.hasFDerivAt.const_add z))

theorem radial_C2 (hc : Continuous f) :
    ContDiffOn ℝ 2 (radial (fun y ↦ f (z + y))) (ball (0:E) r) := by
  have hh := (orbitC_on hf).avg_cont isOpen_ball
  have ht := (orbitB_on hf).succ (m := 0) (by simp) (orbitC_on hf) isOpen_ball
    (orbitB_diff hf) (contDiffOn_zero.mpr hh)
  exact (orbitA_on hc).succ (m := 1) (by simp) (orbitB_on hf) isOpen_ball (orbitA_diff hf) ht

theorem radial_second (hc : Continuous f) {x : E} (hx : x ∈ ball (0:E) r) :
    fderiv ℝ (fderiv ℝ (radial (fun y ↦ f (z + y)))) x = ∫ T, orbitC f z x T ∂rotations E := by
  have he : fderiv ℝ (radial (fun y ↦ f (z + y))) =ᶠ[𝓝 x]
      (fun y ↦ ∫ T, orbitB f z y T ∂rotations E) := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    exact ((orbitA_on hc).avg_deriv (orbitB_on hf) isOpen_ball (orbitA_diff hf) hy).fderiv
  rw [he.fderiv_eq]
  exact ((orbitB_on hf).avg_deriv (orbitC_on hf) isOpen_ball (orbitB_diff hf) hx).fderiv

#print axioms radial_C2
#print axioms radial_second
end
end KiwiLean.P5e.Cone.Caps
