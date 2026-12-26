import KiwiLean.S0003.NewtonKernel
import KiwiLean.S0003.CompactDerivative

/-! Classical shell potential derivatives and their sign. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped Topology
open scoped RealInnerProductSpace
namespace Newton
open Arrangement

variable {d : ℕ} (i : Fin d)

def shell₁ (a : ℝ) (x : Space d) :=
  ∫ θ : Direction d, k₁ i a (x-θ.val) ∂uniform d

def shell₂ (a : ℝ) (x : Space d) :=
  ∫ θ : Direction d, k₂ i a (x-θ.val) ∂uniform d

variable [NeZero d] {a : ℝ} (ap : 0 < a)
include ap

lemma shell_deriv (x : Space d) (t : ℝ) :
    HasDerivAt (fun s => shell a (x + s • axis i))
      (shell₁ i a (x + t • axis i)) t := by
  refine compact_deriv (uniform d)
    (F := fun u θ => kernel a (x+u • axis i) θ.val)
    (G := fun u θ => k₁ i a (x+u • axis i - θ.val)) ?_ ?_ ?_ t
  · exact (kernel_cont (d := d) ap).comp (f := fun p : ℝ × Direction d => (x+p.1 • axis i,p.2.val)) ((continuous_const.add
      (continuous_fst.smul continuous_const)).prodMk
      (continuous_subtype_val.comp continuous_snd))
  · exact (k₁_cont i ap).comp (f := fun p : ℝ × Direction d => x+p.1 • axis i - p.2.val) ((continuous_const.add
      (continuous_fst.smul continuous_const)).sub
      (continuous_subtype_val.comp continuous_snd))
  intro u θ
  simpa only [kernel,k₁,sub_add_eq_add_sub] using base_deriv i ap (x-θ.val) u (power d)

lemma shell_deriv₂ (x : Space d) (t : ℝ) :
    HasDerivAt (fun s => shell₁ i a (x + s • axis i))
      (shell₂ i a (x + t • axis i)) t := by
  have C : Continuous (fun p : ℝ × Direction d => x+p.1 • axis i-p.2.val) :=
    (continuous_const.add (continuous_fst.smul continuous_const)).sub
      (continuous_subtype_val.comp continuous_snd)
  refine compact_deriv (uniform d)
    (F := fun u θ => k₁ i a (x+u • axis i - θ.val))
    (G := fun u θ => k₂ i a (x+u • axis i - θ.val))
    ((k₁_cont i ap).comp C) ((k₂_cont i ap).comp C) ?_ t
  intro u θ
  simpa only [sub_add_eq_add_sub] using second_deriv i ap (x-θ.val) u

lemma shell_laplace (hd : 3 ≤ d) (x : Space d) : ∑ i, shell₂ i a x ≤ 0 := by
  have H (i : Fin d) : Continuous (fun θ : Direction d => k₂ i a (x-θ.val)) :=
    (k₂_cont i ap).comp (f := fun θ : Direction d => x-θ.val) (continuous_const.sub continuous_subtype_val)
  have I (i : Fin d) : Integrable (fun θ : Direction d => k₂ i a (x-θ.val)) (uniform d) :=
    integrableOn_univ.mp ((H i).continuousOn.integrableOn_compact' isCompact_univ MeasurableSet.univ)
  unfold shell₂
  rw [← integral_finsetSum _ (fun i _ => I i)]
  exact integral_nonpos fun θ => laplace_nonpos ap hd _

end Newton
end KiwiLean.S0003
