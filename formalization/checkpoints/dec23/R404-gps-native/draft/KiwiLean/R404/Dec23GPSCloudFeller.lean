import KiwiLean.R404.Dec23GPSCloudStratum

/-! Full bounded continuous readout after sampling a Poisson cloud from
an arbitrary random critical-state/finite-pivotal-measure pair. Tests
may depend jointly and nonlinearly on the critical state and *every*
sampled spatial point, separately on each finite count. This is stronger
than convergence only of the Laplace functional and includes zero mass. -/
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Set Function
open scoped ENNReal NNReal Topology BoundedContinuousFunction BigOperators Classical
namespace KiwiLean.R404.GPSPoisson

variable {X Z:Type*} [MetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
variable [MetricSpace Z] [SecondCountableTopology Z] [MeasurableSpace Z] [BorelSpace Z] [Nonempty Z]

def finiteRead (H:∀n:ℕ,X×Draws n Z→ᵇℝ) (x:X) (c:Cloud Z):ℝ:=
  H c.1 (x,(Finset.range c.1).restrict c.2)

omit [SecondCountableTopology X] [Nonempty Z] in
theorem finite_read_meas (H:∀n:ℕ,X×Draws n Z→ᵇℝ) (x:X):Measurable (finiteRead H x):=by
  apply measurable_from_prod_countable_right
  intro n
  exact (H n).continuous.measurable.comp (measurable_const.prodMk (Measurable.of_eval (fun j=>measurable_pi_apply j.val)))

def sampled (H:∀n:ℕ,X×Draws n Z→ᵇℝ) (p:X×FiniteMeasure Z):ℝ:=
  ∫c,finiteRead H p.1 c ∂actualCloud p.2

omit [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology Z] [BorelSpace Z] in
theorem sampled_bound (H:∀n:ℕ,X×Draws n Z→ᵇℝ) {K:ℝ} (bound:∀n,‖H n‖≤K) (p:X×FiniteMeasure Z):
    ‖sampled H p‖≤K :=by
  simpa only [sampled,probReal_univ,mul_one] using norm_integral_le_of_norm_le_const
    (μ:=actualCloud p.2) (f:=finiteRead H p.1) (Eventually.of_forall (fun c=>((H c.1).norm_coe_le_norm _).trans (bound _)))

theorem sampled_series (H:∀n:ℕ,X×Draws n Z→ᵇℝ) {K:ℝ} (bound:∀n,‖H n‖≤K) (p:X×FiniteMeasure Z):
    sampled H p=∑'n:ℕ,weight (p.2.mass:ℝ) n*rowExpected (H n) p := by
  let μ:=p.2
  let pool:=Measure.infinitePi (fun _:ℕ=>(μ.normalize:Measure Z))
  have I:Integrable (finiteRead H p.1) (actualCloud μ):=(integrable_const K).mono' (finite_read_meas H p.1).aestronglyMeasurable
    (Eventually.of_forall (fun c=>((H c.1).norm_coe_le_norm _).trans (bound _)))
  change (∫c,finiteRead H p.1 c ∂(poissonMeasure μ.mass).prod pool)=_
  rw [integral_prod (finiteRead H p.1) I,integral_poissonMeasure]
  apply tsum_congr
  intro n;rw [smul_eq_mul];congr 1
  let f (z:Draws n Z):=H n (p.1,z)
  have mf:Measurable f:=(H n).continuous.measurable.comp (measurable_const.prodMk measurable_id)
  have cut:=integral_restrict_infinitePi (fun _:ℕ=>(μ.normalize:Measure Z)) (s:=Finset.range n) (f:=f) mf.aestronglyMeasurable
  change (∫c,f ((Finset.range n).restrict c) ∂pool)=_
  rw [cut,row_formula]

theorem sampled_continuous (H:∀n:ℕ,X×Draws n Z→ᵇℝ) {K:ℝ} (bound:∀n,‖H n‖≤K):
    Continuous (sampled H) := by
  have E:sampled H=fun p=>∑'n:ℕ,weight (p.2.mass:ℝ) n*rowExpected (H n) p:=funext (sampled_series H bound)
  rw [E]
  apply continuous_iff_continuousAt.mpr
  intro p
  let b:ℝ:=p.2.mass+1
  have kn:0≤K:=(norm_nonneg _).trans (bound 0)
  have bn:0≤b:=by dsimp [b];positivity
  have sum:Summable (fun n:ℕ=>b^n/(n.factorial:ℝ)*K):=
    (NormedSpace.expSeries_div_hasSum_exp b).summable.mul_right K
  apply tendsto_tsum_of_dominated_convergence sum (fun n=>(weighted_row_continuous (H n)).continuousAt)
  have mass:Continuous (fun q:X×FiniteMeasure Z=>(q.2.mass:ℝ)):=
    NNReal.continuous_coe.comp (FiniteMeasure.continuous_mass.comp continuous_snd)
  filter_upwards [mass.continuousAt.eventually (eventually_lt_nhds (show (p.2.mass:ℝ)<b by dsimp [b];linarith))] with q qm n
  have non:0≤(q.2.mass:ℝ):=q.2.mass.property
  have wt : 0≤weight (q.2.mass:ℝ) n:=by unfold weight;positivity
  have wp:weight (q.2.mass:ℝ) n≤b^n/(n.factorial:ℝ):=by
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h:=(mul_le_of_le_one_left (pow_nonneg non n) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr non)))
    exact h.trans (pow_le_pow_left₀ non qm.le n)
  rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg wt]
  exact mul_le_mul wp ((row_le _ q).trans (bound _)) (norm_nonneg _) (div_nonneg (pow_nonneg bn n) (by positivity))

variable [MeasurableSpace (FiniteMeasure Z)] [OpensMeasurableSpace (X×FiniteMeasure Z)]
/-- The nonlinear stable expectation for any jointly weakly converging
critical-field and unmarked-measure laws. -/
theorem stable_sampled {ι:Type*} {l:Filter ι} {v:ι→ProbabilityMeasure (X×FiniteMeasure Z)}
    {ν:ProbabilityMeasure (X×FiniteMeasure Z)} (weak:Tendsto v l (𝓝 ν))
    (H:∀n:ℕ,X×Draws n Z→ᵇℝ) {K:ℝ} (bound:∀n,‖H n‖≤K):
    Tendsto (fun n=>∫p,sampled H p ∂(v n:Measure (X×FiniteMeasure Z))) l
      (𝓝 (∫p,sampled H p ∂(ν:Measure (X×FiniteMeasure Z)))) := by
  let f:(X×FiniteMeasure Z)→ᵇℝ:=BoundedContinuousFunction.ofNormedAddCommGroup (sampled H) (sampled_continuous H bound) K (sampled_bound H bound)
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp weak f

#print axioms sampled_continuous
#print axioms stable_sampled
end KiwiLean.R404.GPSPoisson
