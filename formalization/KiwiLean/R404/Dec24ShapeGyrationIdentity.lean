import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-! K1613 Section 5: exact pair-distance and barycenter formulas in
Euclidean physical coordinates, without identifying Euclidean distance
with the lattice supremum radius. -/
noncomputable section
namespace KiwiLean.R404.Shape
open Set MeasureTheory ProbabilityTheory Finset
open scoped ENNReal ProbabilityTheory

theorem scalar_pair_variance {E : Type*} [MeasurableSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] {f : E → ℝ} (hf : MemLp f 2 μ) :
    (∫ p : E × E, (f p.1-f p.2)^2 ∂(μ.prod μ)) =
      2 * Var[f; μ] := by
  let X : E × E → ℝ := fun p => f p.1-f p.2
  have hX : MemLp X 2 (μ.prod μ) := (hf.comp_fst μ).sub (hf.comp_snd μ)
  have hmean : ∫ p, X p ∂(μ.prod μ) = 0 := by
    change (∫ p : E × E, f p.1-f p.2 ∂(μ.prod μ)) = 0
    rw [integral_sub ((hf.comp_fst μ).integrable (by norm_num))
      ((hf.comp_snd μ).integrable (by norm_num)),integral_fun_fst,integral_fun_snd]
    simp
  have hvar : Var[X; μ.prod μ] = 2 * Var[f; μ] := by
    change Var[fun p : E × E => f p.1-f p.2; μ.prod μ] = _
    simp only [sub_eq_add_neg]
    change Var[fun p : E × E => f p.1 + (-f) p.2; μ.prod μ] = _
    calc
      _ = Var[f; μ] + Var[-f; μ] := variance_add_prod hf hf.neg
      _ = _ := by rw [variance_neg]; ring
  rw [variance_eq_integral hX.aemeasurable,hmean] at hvar
  simpa only [X,sub_zero] using hvar

theorem euclidean_pair_variance {E ι : Type*} [MeasurableSpace E] [Fintype ι]
    (μ : Measure E) [IsProbabilityMeasure μ] {f : E → EuclideanSpace ℝ ι}
    (hf : ∀ i, MemLp (fun x => f x i) 2 μ) :
    (∫ p : E × E, dist (f p.1) (f p.2)^2 ∂(μ.prod μ))/2 =
      ∑ i, ∫ x, (f x i - ∫ y, f y i ∂μ)^2 ∂μ := by
  have each (i : ι) :
      Integrable (fun p : E × E => (f p.1 i-f p.2 i)^2) (μ.prod μ) :=
    (((hf i).comp_fst μ).sub ((hf i).comp_snd μ)).integrable_sq
  have norm_eq (p : E × E) :
      dist (f p.1) (f p.2)^2 = ∑ i, (f p.1 i-f p.2 i)^2 := by
    rw [dist_eq_norm,EuclideanSpace.real_norm_sq_eq]
    rfl
  simp_rw [norm_eq]
  rw [integral_finsetSum _ (fun i _ => each i)]
  simp_rw [scalar_pair_variance μ (hf _)]
  rw [← Finset.mul_sum]
  have Evar (i : ι) : Var[fun x => f x i; μ] =
      ∫ x, (f x i - ∫ y, f y i ∂μ)^2 ∂μ :=
    variance_eq_integral (hf i).aemeasurable
  simp_rw [Evar]
  ring

#print axioms scalar_pair_variance
#print axioms euclidean_pair_variance
end KiwiLean.R404.Shape
end
