import KiwiLean.R404.Dec23GPSPoissonCutoff
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! A genuinely probabilistic version of the cutoff calculation. On a
finite eligible site set each mark is an actual independent Bernoulli
variable, and the integrand is the Laplace functional of the resulting
atomic measure. No discrete or continuum Laplace transform is assumed. -/
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology BigOperators
namespace KiwiLean.R404.GPSPoisson

def markedLaplace {ι : Type*} (S : Finset ι) (p : Icc (0:ℝ) 1) (f : ι → ℝ) : ℝ :=
  ∫ b : S → Bool, Real.exp (-(∑ i : S, if b i then f i else 0))
    ∂Measure.pi (fun _ : S => bernoulliMeasure true false p)

theorem markedLaplace_eq {ι : Type*} (S : Finset ι) (p : Icc (0:ℝ) 1) (f : ι → ℝ) :
    markedLaplace S p f = ∏ i ∈ S, (1-(p:ℝ)*(1-Real.exp (-f i))) := by
  let c (i : S) (b : Bool) : ℝ := if b then Real.exp (-f i) else 1
  have E (b : S → Bool) : Real.exp (-(∑ i : S, if b i then f i else 0)) = ∏ i : S, c i (b i) := by
    rw [← Finset.sum_neg_distrib,Real.exp_sum]
    apply Finset.prod_congr rfl
    intro i _
    cases b i <;> simp [c]
  unfold markedLaplace
  simp_rw [E]
  rw [integral_fintype_prod_eq_prod c]
  simp_rw [integral_bernoulliMeasure]
  have C (i : S) : (p:ℝ) • c i true + (1-(p:ℝ)) • c i false =
      1-(p:ℝ)*(1-Real.exp (-f i)) := by simp [c]; ring
  simp_rw [C]
  exact Finset.prod_attach S (fun i => 1-(p:ℝ)*(1-Real.exp (-f i)))

theorem markedLaplace_limit {ι : Type*} (S : ℕ → Finset ι) (f : ℕ → ι → ℝ)
    (p : ℕ → Icc (0:ℝ) 1) {a : ℝ} (p0 : Tendsto (fun n => (p n:ℝ)) atTop (𝓝 0))
    (hf : ∀ n i, i ∈ S n → 0 ≤ f n i)
    (hI : Tendsto (fun n => (p n:ℝ) * ∑ i ∈ S n, (1-Real.exp (-f n i))) atTop (𝓝 a)) :
    Tendsto (fun n => markedLaplace (S n) (p n) (f n)) atTop (𝓝 (Real.exp (-a))) := by
  simp only [markedLaplace_eq]
  refine tendsto_laplace_product S _ (fun n => (p n).property.1) p0 (fun n i hi => ?_) hI
  refine ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hf n i hi))),?_⟩
  linarith only [Real.exp_pos (-f n i)]

/-- Exponential site holding times select each eligible site by physical
time T with probability 1-exp(-r T); the rate-normalized intensity tends
to T even for arbitrary positive real mesh rates tending to zero. -/
theorem tendsto_mark_rate (T : ℝ) {r : ℕ → ℝ} (rp : ∀ n, 0 < r n) (r0 : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun n => (1-Real.exp (-T*r n))/r n) atTop (𝓝 T) := by
  let g : ℝ → ℝ := fun x => 1-Real.exp (-T*x)
  have D : HasDerivAt g T 0 := by
    convert (((hasDerivAt_id (0:ℝ)).const_mul (-T)).exp.const_sub 1) using 1 <;> simp [g]
  have h := D.tendsto_slope_zero
  have sub : Tendsto r atTop (𝓝[≠] (0:ℝ)) := tendsto_nhdsWithin_iff.mpr
    ⟨r0,Eventually.of_forall (fun n => (rp n).ne')⟩
  have lim := h.comp sub
  simpa [g,div_eq_inv_mul,Function.comp_def] using lim

theorem physical_pivotal_laplace {ι : Type*} (S : ℕ → Finset ι) (f : ℕ → ι → ℝ)
    {r : ℕ → ℝ} (rp : ∀ n, 0 < r n) (r0 : Tendsto r atTop (𝓝 0)) (T : ℝ) (hT : 0 ≤ T)
    (hf : ∀ n i, i ∈ S n → 0 ≤ f n i) {a : ℝ}
    (hI : Tendsto (fun n => r n * ∑ i ∈ S n, (1-Real.exp (-f n i))) atTop (𝓝 a)) :
    ∃ p : ℕ → Icc (0:ℝ) 1, (∀ n, (p n:ℝ) = 1-Real.exp (-T*r n)) ∧
      Tendsto (fun n => markedLaplace (S n) (p n) (f n)) atTop (𝓝 (Real.exp (-(T*a)))) := by
  let p : ℕ → Icc (0:ℝ) 1 := fun n => ⟨1-Real.exp (-T*r n),
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hT) (rp n).le)),
    by linarith only [Real.exp_pos (-T*r n)]⟩
  have p0 : Tendsto (fun n => (p n:ℝ)) atTop (𝓝 0) := by
    simpa only [p,mul_zero,Real.exp_zero,sub_self] using
      (tendsto_const_nhds (x:=(1:ℝ))).sub ((r0.const_mul (-T)).rexp)
  refine ⟨p,fun _ => rfl,markedLaplace_limit S f p p0 hf ?_⟩
  apply ((tendsto_mark_rate T rp r0).mul hI).congr
  intro n
  dsimp [p]
  field_simp [(rp n).ne']

#print axioms markedLaplace_eq
#print axioms physical_pivotal_laplace
end KiwiLean.R404.GPSPoisson
