import KiwiLean.R404.Dec23GPSFinitePoissonCloud
import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.Analysis.Normed.Group.Tannery

/-! Continuity of each *nonlinear* test on the n-point stratum of the
Poisson sampler. The normalized spatial law need not be continuous
at the zero measure: there the n>0 stratum has vanishing true intensity
weight, while the empty stratum has no spatial coordinate at all. -/
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Set Function
open scoped ENNReal NNReal Topology BoundedContinuousFunction BigOperators Classical
namespace KiwiLean.R404.GPSPoisson

variable {X Z:Type*} [MetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
variable [MetricSpace Z] [SecondCountableTopology Z] [MeasurableSpace Z] [BorelSpace Z] [Nonempty Z]

abbrev Draws (n:ℕ) (Z:Type*):=Finset.range n→Z

def rowLaw (n:ℕ) (p:X×FiniteMeasure Z):ProbabilityMeasure (X×Draws n Z) :=
  (diracProba p.1).prod (ProbabilityMeasure.pi (fun _:Finset.range n=>p.2.normalize))

def rowExpected {n:ℕ} (H:X×Draws n Z→ᵇℝ) (p:X×FiniteMeasure Z):ℝ:=
  ∫y,H y ∂(rowLaw n p:Measure (X×Draws n Z))

theorem row_formula {n:ℕ} (H:X×Draws n Z→ᵇℝ) (x:X) (m:FiniteMeasure Z):
    rowExpected H (x,m) = ∫u,H (x,u) ∂Measure.pi (fun _:Finset.range n=>(m.normalize:Measure Z)) := by
  let P:=Measure.pi fun _:Finset.range n=>(m.normalize:Measure Z)
  let : IsProbabilityMeasure P:=by dsimp only [P];infer_instance
  have I:Integrable (fun y:X×Draws n Z=>H y) ((Measure.dirac x).prod P):=H.integrable (μ:=(Measure.dirac x).prod P)
  change (∫y,H y ∂(Measure.dirac x).prod P)=_
  rw [integral_prod (fun y=>H y) I]
  exact integral_dirac _ _

omit [SecondCountableTopology X] [BorelSpace X] [SecondCountableTopology Z] [BorelSpace Z] in
theorem row_le {n:ℕ} (H:X×Draws n Z→ᵇℝ) (p:X×FiniteMeasure Z) : ‖rowExpected H p‖≤‖H‖ := by
  simpa only [rowExpected,probReal_univ,mul_one] using
    norm_integral_le_of_norm_le_const (μ:=(rowLaw n p:Measure (X×Draws n Z))) (Eventually.of_forall H.norm_coe_le_norm)

theorem row_continuous_nonzero {n:ℕ} (H:X×Draws n Z→ᵇℝ) (p:X×FiniteMeasure Z) (nz:p.2≠0):
    ContinuousAt (rowExpected H) p := by
  have P:Tendsto (fun q:X×FiniteMeasure Z=>q.2.normalize) (𝓝 p) (𝓝 p.2.normalize):=
    FiniteMeasure.tendsto_normalize_of_tendsto continuous_snd.continuousAt nz
  have sample:Tendsto (fun q:X×FiniteMeasure Z=>ProbabilityMeasure.pi (fun _:Finset.range n=>q.2.normalize))
      (𝓝 p) (𝓝 (ProbabilityMeasure.pi (fun _:Finset.range n=>p.2.normalize))):=
    ProbabilityMeasure.continuous_pi.continuousAt.comp (tendsto_pi_nhds.mpr (fun _=>P))
  have L:Tendsto (rowLaw n) (𝓝 p) (𝓝 (rowLaw n p)):=
    ProbabilityMeasure.continuous_prod.continuousAt.comp ((continuous_diracProba.comp continuous_fst).continuousAt.prodMk_nhds sample)
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp L H

def weight (t:ℝ) (n:ℕ):ℝ:=Real.exp (-t)*t^n/(n.factorial:ℝ)
theorem continuous_weight (n:ℕ):Continuous (fun t:ℝ=>weight t n):=by unfold weight;fun_prop

private theorem row_zero (H:X×Draws 0 Z→ᵇℝ) (p:X×FiniteMeasure Z):
    rowExpected H p=H (p.1,fun j=>False.elim (by have:=Finset.mem_range.mp j.property;omega)) := by
  rw [row_formula]
  have e (u:Draws 0 Z):u=(fun j=>False.elim (by have:=Finset.mem_range.mp j.property;omega)) := by
    funext j;exact False.elim (by have:=Finset.mem_range.mp j.property;omega)
  conv_lhs=>arg 2;intro u;rw [e u]
  rw [integral_const,probReal_univ,one_smul]

theorem weighted_row_continuous {n:ℕ} (H:X×Draws n Z→ᵇℝ):
    Continuous (fun p:X×FiniteMeasure Z=>weight (p.2.mass:ℝ) n*rowExpected H p) := by
  have mass:Continuous (fun p:X×FiniteMeasure Z=>(p.2.mass:ℝ)):=
    NNReal.continuous_coe.comp (FiniteMeasure.continuous_mass.comp continuous_snd)
  have cw:=(continuous_weight n).comp mass
  apply continuous_iff_continuousAt.mpr
  intro p
  by_cases nz:p.2≠0
  · exact cw.continuousAt.mul (row_continuous_nonzero H p nz)
  push Not at nz
  cases n with
  | zero =>
    simp_rw [row_zero]
    exact cw.continuousAt.mul (H.continuous.comp (continuous_fst.prodMk continuous_const)).continuousAt
  | succ k =>
    have zero:weight (p.2.mass:ℝ) (k+1)=0:=by simp [weight,nz,FiniteMeasure.zero_mass]
    change Tendsto _ _ (𝓝 (_*_))
    rw [zero,zero_mul,tendsto_zero_iff_norm_tendsto_zero]
    have vanish:Tendsto (fun q:X×FiniteMeasure Z=>‖weight (q.2.mass:ℝ) (k+1)‖*‖H‖) (𝓝 p) (𝓝 (0*‖H‖)):=by
      have hw:Tendsto (fun q:X×FiniteMeasure Z=>‖weight (q.2.mass:ℝ) (k+1)‖) (𝓝 p) (𝓝 ‖weight (p.2.mass:ℝ) (k+1)‖):= cw.continuousAt.norm
      rw [zero,norm_zero] at hw
      exact hw.mul_const _
    rw [zero_mul] at vanish
    apply squeeze_zero (fun _=>norm_nonneg _) (fun q=>?_) vanish
    rw [norm_mul];exact mul_le_mul_of_nonneg_left (row_le H q) (norm_nonneg _)

#print axioms weighted_row_continuous
end KiwiLean.R404.GPSPoisson
