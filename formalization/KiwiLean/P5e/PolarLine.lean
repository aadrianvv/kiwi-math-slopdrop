import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Directional derivatives for the Euclidean polar decomposition.
The second derivative is the actual Hessian appearing in Mathlib's
Laplacian, not an operator postulated to agree with it. -/
namespace KiwiLean.P5e.Cone.Mesh.Polar
open Filter Real InnerProductSpace Laplacian
open scoped Topology
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {x : E}

def ray (x v : E) (t : ℝ) := x + t • v

@[simp] theorem ray_zero (x v : E) : ray x v 0 = x := by simp [ray]

theorem ray_deriv (x v : E) : HasDerivAt (ray x v) v 0 := by
  change HasDerivAt (fun t : ℝ ↦ x + t • v) v 0
  simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x

theorem ray_tendsto (x v : E) : Tendsto (ray x v) (𝓝 0) (𝓝 x) := by
  simpa only [ray_zero] using (ray_deriv x v).continuousAt.tendsto

def first (f : E → ℝ) (v x : E) := fderiv ℝ f x v

def second (f : E → ℝ) (v x : E) := fderiv ℝ (fderiv ℝ f) x v v

theorem first_line (hf : DifferentiableAt ℝ f x) (v : E) :
    HasDerivAt (fun t ↦ f (ray x v t)) (first f v x) 0 :=
  hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 (ray_deriv x v) (ray_zero x v).symm

theorem second_line (hf : ContDiffAt ℝ 2 f x) (v : E) :
    HasDerivAt (fun t ↦ first f v (ray x v t)) (second f v x) 0 := by
  have hh : ContDiffAt ℝ 1 (fderiv ℝ f) x := hf.fderiv_right (le_of_eq one_add_one_eq_two)
  have he := hh.differentiableAt_one.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (ray_deriv x v) (ray_zero x v).symm
  simpa only [first,second,Function.comp_apply,map_zero,add_zero] using
    he.clm_apply (hasDerivAt_const (0:ℝ) v)

theorem second_eq (f : E → ℝ) (v x : E) :
    second f v x = iteratedFDeriv ℝ 2 f x ![v,v] :=
  bilinearIteratedFDerivTwo_eq_iteratedFDeriv f x v v

theorem sum_second [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (f : E → ℝ) (x : E) :
    (∑ i, second f (b i) x) = Δ f x := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f b]
  simp only [second_eq]

/-- A function constant on each positive ray. -/
def Angular (f : E → ℝ) : Prop := ∀ r : ℝ, 0 < r → ∀ x, f (r • x) = f x

theorem Angular.radial (h : Angular f) (hf : DifferentiableAt ℝ f x) :
    first f x x = 0 := by
  refine (first_line hf x).unique ((hasDerivAt_const (0:ℝ) (f x)).congr_of_eventuallyEq ?_)
  filter_upwards [eventually_gt_nhds (show (-1:ℝ) < 0 by norm_num)] with t ht
  rw [show ray x x t = (1+t) • x from (by simp [ray,add_smul])]
  exact h _ (by linarith) _

theorem Angular.radial_second (h : Angular f) (hf : ContDiffAt ℝ 2 f x) :
    second f x x = 0 := by
  refine (second_line hf x).unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq ?_)
  filter_upwards [eventually_gt_nhds (show (-1:ℝ) < 0 by norm_num),
    (ray_tendsto x x).eventually (hf.eventually (by simp))] with t ht h₁
  have ha := h.radial (h₁.differentiableAt (by simp))
  have he : ray x x t = (1+t) • x := by simp [ray,add_smul]
  change first f x (ray x x t) = 0
  unfold first at ha ⊢
  have hu : fderiv ℝ f (ray x x t) ((1+t) • x) = 0 := by rwa [← he]
  rw [map_smul,smul_eq_mul] at hu
  exact (mul_eq_zero.mp hu).resolve_left (by linarith)

#print axioms second_line
#print axioms sum_second
#print axioms Angular.radial_second
end
end KiwiLean.P5e.Cone.Mesh.Polar
