import KiwiLean.R404.Dec23GPSPhysicalSpaceTime
import KiwiLean.R404.Dec23GPSAtomicPivotalMean
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.MeasureTheory.Integral.Pi

/-! Explicit continuum finite Poisson cloud: a genuine Poisson sample
count and a countable independent sequence of samples from the normalized
unmarked intensity. Its Laplace functional is *derived*, not taken as an
axiom or used as a definition of point process. Zero intensity is included. -/
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BoundedContinuousFunction BigOperators Classical
namespace KiwiLean.R404.GPSPoisson

theorem poisson_pgf (r : ℝ≥0) (a : ℝ) :
    (∫n,a^n ∂poissonMeasure r)=Real.exp ((r:ℝ)*(a-1)) := by
  rw [integral_poissonMeasure]
  calc ∑' n : ℕ,(Real.exp (-(r:ℝ))*(r:ℝ)^n/(n.factorial:ℝ)) • a^n
    _ = ∑' n : ℕ,Real.exp (-(r:ℝ))*(((r:ℝ)*a)^n/(n.factorial:ℝ)) := by
      congr with n;rw [mul_pow,smul_eq_mul];ring
    _ = Real.exp (-(r:ℝ))* ∑' n : ℕ, ((r:ℝ)*a)^n/(n.factorial:ℝ) := tsum_mul_left
    _ = Real.exp ((r:ℝ)*(a-1)) := by
      rw [(NormedSpace.expSeries_div_hasSum_exp ((r:ℝ)*a)).tsum_eq,← Real.exp_eq_exp_ℝ,←Real.exp_add]
      congr 1;ring

variable {Z : Type*} [MeasurableSpace Z]
abbrev Cloud (Z : Type*) := ℕ × (ℕ→Z)
def sampleLaw (p : ProbabilityMeasure Z) (intensity : ℝ≥0) : Measure (Cloud Z) :=
  (poissonMeasure intensity).prod (Measure.infinitePi (fun _ : ℕ => (p:Measure Z)))

instance sample_probability (p : ProbabilityMeasure Z) (intensity : ℝ≥0) : IsProbabilityMeasure (sampleLaw p intensity) := by
  dsimp [sampleLaw];infer_instance

def sampleRead (h : Z→ℝ) (c : Cloud Z) : ℝ :=
  ∏j : Finset.range c.1, h (c.2 j.val)

theorem sample_meas {h : Z→ℝ} (m : Measurable h) : Measurable (sampleRead h) := by
  apply measurable_from_prod_countable_right
  intro n
  change Measurable fun u : ℕ→Z => ∏j : Finset.range n,h (u j.val)
  exact Finset.measurable_fun_prod Finset.univ (fun (j : Finset.range n) _ => m.comp (measurable_pi_apply j.val))

theorem sample_kernel (p : ProbabilityMeasure Z) (intensity : ℝ≥0) {h : Z→ℝ} (m : Measurable h)
    (unit : ∀z,h z∈Icc (0:ℝ) 1) :
    (∫c,sampleRead h c ∂sampleLaw p intensity)=Real.exp ((intensity:ℝ)*((∫z,h z ∂(p:Measure Z))-1)) := by
  let μ := Measure.infinitePi (fun _ : ℕ => (p:Measure Z))
  have I : Integrable (sampleRead h) (sampleLaw p intensity) := by
    let P := sampleLaw p intensity
    have : IsProbabilityMeasure P := by dsimp [P,sampleLaw];infer_instance
    refine (integrable_const (μ:=P) (1:ℝ)).mono' (sample_meas m).aestronglyMeasurable (Eventually.of_forall (fun c => ?_))
    change |∏j : Finset.range c.1,h (c.2 j.val)|≤1
    rw [abs_of_nonneg (Finset.prod_nonneg (fun _ _ => (unit _).1))]
    exact Finset.prod_le_one₀ (fun _ _ => (unit _).1) (fun _ _ => (unit _).2)
  have iid (n : ℕ) : (∫u,sampleRead h (n,u) ∂μ)=(∫z,h z ∂(p:Measure Z))^n := by
    let S := Finset.range n
    let f (u : S→Z) := ∏j : S,h (u j)
    have mf : Measurable f := Finset.measurable_fun_prod _ (fun j _ => m.comp (measurable_pi_apply j))
    have L := integral_restrict_infinitePi (fun _ : ℕ => (p:Measure Z)) (s:=S) (f:=f) mf.aestronglyMeasurable
    change (∫u,f (S.restrict u) ∂μ)=_
    rw [L]
    change (∫u,∏j : S,h (u j) ∂Measure.pi (fun _ : S => (p:Measure Z)))=_
    rw [integral_fintype_prod_eq_prod (fun _ : S => h),Finset.prod_const,Finset.card_univ,Fintype.card_coe,Finset.card_range]
  change (∫c,sampleRead h c ∂(poissonMeasure intensity).prod μ)=_
  rw [integral_prod (sampleRead h) I]
  change (∫n,(∫u,sampleRead h (n,u) ∂μ) ∂poissonMeasure intensity)=_
  exact (integral_congr_ae (Eventually.of_forall iid)).trans (poisson_pgf intensity _)

variable [Nonempty Z] [TopologicalSpace Z] [OpensMeasurableSpace Z]

def actualCloud (m : FiniteMeasure Z) : Measure (Cloud Z) := sampleLaw m.normalize m.mass

instance actual_probability (m : FiniteMeasure Z) : IsProbabilityMeasure (actualCloud m) := sample_probability _ _

theorem actual_cloud_laplace (m : FiniteMeasure Z) (f : Z→ᵇℝ) (nn : ∀z,0≤f z) :
    (∫c,sampleRead (fun z => Real.exp (-f z)) c ∂actualCloud m)=
    Real.exp (-(∫z,(1-Real.exp (-f z)) ∂(m:Measure Z))) := by
  let h (z : Z) := Real.exp (-f z)
  have mh : Measurable h := Real.continuous_exp.measurable.comp f.continuous.measurable.neg
  have unit (z) : h z∈Icc (0:ℝ) 1 :=
    ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr (nn z))⟩
  have iH : Integrable h (m.normalize:Measure Z) := (integrable_const (1:ℝ)).mono' mh.aestronglyMeasurable
    (Eventually.of_forall (fun z => (abs_of_nonneg (unit z).1).trans_le (unit z).2))
  have mass : (m:Measure Z)=m.mass • (m.normalize:Measure Z) :=
    congrArg (fun q : FiniteMeasure Z => (q:Measure Z)) m.self_eq_mass_smul_normalize
  change (∫c,sampleRead h c ∂sampleLaw m.normalize m.mass)=_
  rw [sample_kernel _ _ mh unit]
  congr 1
  conv_rhs => rw [mass,integral_smul_nnreal_measure,integral_sub (integrable_const (1:ℝ)) iH,integral_const]
  simp only [NNReal.smul_def,smul_eq_mul,probReal_univ,one_mul]
  change (m.mass:ℝ)*((∫z,h z ∂(m.normalize:Measure Z))-1)= -((m.mass:ℝ)*(1-∫z,h z ∂(m.normalize:Measure Z)))
  ring

#print axioms actual_cloud_laplace
end KiwiLean.R404.GPSPoisson
