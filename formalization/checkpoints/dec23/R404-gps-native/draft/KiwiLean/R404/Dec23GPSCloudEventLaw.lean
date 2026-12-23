import KiwiLean.R404.Dec23GPSCloudFeller
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! Portmanteau for the actual Poisson cutoff, with a different discontinuous
event on every finite count stratum. At zero intensity the positive-count
rows vanish without any continuity of normalization; the zero-count row
always depends only on the unmarked state. -/
noncomputable section
open Real MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology BoundedContinuousFunction BigOperators Classical
namespace KiwiLean.R404.GPSPoisson
variable {X Z:Type*} [MetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
variable [MetricSpace Z] [SecondCountableTopology Z] [MeasurableSpace Z] [BorelSpace Z] [Nonempty Z]

def selected (E:∀n:ℕ,Set (X×Draws n Z)) (x:X):Set (Cloud Z) :=
  {c | (x,(Finset.range c.1).restrict c.2)∈E c.1}

omit [MetricSpace X] [BorelSpace X] [MetricSpace Z] [SecondCountableTopology Z] [BorelSpace Z] [SecondCountableTopology X] [Nonempty Z] in
theorem selected_meas (E:∀n:ℕ,Set (X×Draws n Z)) (m:∀n,MeasurableSet (E n)) (x:X):
    MeasurableSet (selected E x):=by
  let f (c:Cloud Z):Bool:=decide (c∈selected E x)
  have mf:Measurable f:=by
    apply measurable_from_prod_countable_right
    intro n;apply measurable_to_bool
    have same:(fun s=>f (n,s)) ⁻¹' {true}=(fun s=>(x,(Finset.range n).restrict s)) ⁻¹' E n:=by
      ext s;change decide ((x,(Finset.range n).restrict s)∈E n)=true ↔ _;exact ⟨of_decide_eq_true,fun h=>decide_eq_true h⟩
    rw [same]
    exact (measurable_const.prodMk (Measurable.of_eval (fun j=>measurable_pi_apply j.val))) (m n)
  have eq:selected E x=f ⁻¹' {true}:=by ext c;simp [f]
  rw [eq];exact mf (measurableSet_singleton true)

def rowProb (E:∀n:ℕ,Set (X×Draws n Z)) (p:X×FiniteMeasure Z) (n:ℕ):ℝ:=
  (rowLaw n p:Measure (X×Draws n Z)).real (E n)

omit [MetricSpace X] [MetricSpace Z] [SecondCountableTopology X] [BorelSpace X] [SecondCountableTopology Z] [BorelSpace Z] in
theorem row_unit (E:∀n:ℕ,Set (X×Draws n Z)) (p:X×FiniteMeasure Z) (n:ℕ) : rowProb E p n∈Icc (0:ℝ) 1 :=
  ⟨measureReal_nonneg,measureReal_le_one⟩

omit [MetricSpace X] [BorelSpace X] [BorelSpace Z] [SecondCountableTopology X] in
theorem selected_series (E:∀n:ℕ,Set (X×Draws n Z)) (m:∀n,MeasurableSet (E n)) (p:X×FiniteMeasure Z):
    (actualCloud p.2).real (selected E p.1)=∑'n:ℕ,weight (p.2.mass:ℝ) n*rowProb E p n :=by
  let μ:=p.2
  let pool:=Measure.infinitePi (fun _:ℕ=>(μ.normalize:Measure Z))
  let S:=selected E p.1
  have sm:MeasurableSet S:=selected_meas E m p.1
  rw [←integral_indicator_one sm]
  have I:Integrable (S.indicator (1:Cloud Z→ℝ)) (actualCloud μ):=(integrable_const 1).indicator sm
  change (∫c,S.indicator 1 c ∂(poissonMeasure μ.mass).prod pool)=_
  rw [integral_prod (S.indicator 1) I,integral_poissonMeasure]
  apply tsum_congr;intro n;rw [smul_eq_mul];congr 1
  let B:=Prod.mk p.1 ⁻¹' E n
  have mb:MeasurableSet B:=measurable_prodMk_left (m n)
  let f:Draws n Z→ℝ:=B.indicator 1
  have cut:=integral_restrict_infinitePi (fun _:ℕ=>(μ.normalize:Measure Z)) (s:=Finset.range n) (f:=f)
    ((measurable_const.indicator mb).aestronglyMeasurable)
  have point (s:ℕ→Z):S.indicator (1:Cloud Z→ℝ) (n,s)=f ((Finset.range n).restrict s):=by
    by_cases h:(p.1,(Finset.range n).restrict s)∈E n <;> simp [S,selected,f,B,h]
  simp_rw [point]
  rw [cut,show f=B.indicator 1 from rfl,integral_indicator_one mb]
  change _=((Measure.dirac p.1).prod (Measure.pi (fun _:Finset.range n=>(μ.normalize:Measure Z)))).real (E n)
  rw [Measure.dirac_prod, map_measureReal_apply measurable_prodMk_left (m n)]

private theorem row_move {ι:Type*} {l:Filter ι} {p:X×FiniteMeasure Z} {v:ι→X×FiniteMeasure Z}
    (move:Tendsto v l (𝓝 p)) (n:ℕ) (nz:p.2≠0 ∨ n=0):
    Tendsto (fun i=>rowLaw n (v i)) l (𝓝 (rowLaw n p)):=by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro H
  rcases nz with non|rfl
  · exact (row_continuous_nonzero H p non).tendsto.comp move
  · let emp:Draws 0 Z:=fun j=>False.elim (by have:=Finset.mem_range.mp j.property;omega)
    have E (a:X×FiniteMeasure Z):rowExpected H a=H (a.1,emp):=by
      rw [row_formula]
      have one (u:Draws 0 Z):u=emp:=by funext j;exact False.elim (by have:=Finset.mem_range.mp j.prop;omega)
      conv_lhs=>arg 2;intro u;rw [one u]
      rw [integral_const,probReal_univ,one_smul]
    change Tendsto (fun i=>rowExpected H (v i)) l (𝓝 (rowExpected H p))
    simp_rw [E];exact (H.continuous.tendsto (p.1,emp)).comp (((continuous_fst.tendsto p).comp move).prodMk_nhds tendsto_const_nhds)

theorem conditional_selected_limit {ι:Type*} {l:Filter ι} {p:X×FiniteMeasure Z} {v:ι→X×FiniteMeasure Z}
    (move:Tendsto v l (𝓝 p)) (E:∀n:ℕ,Set (X×Draws n Z)) (m:∀n,MeasurableSet (E n))
    (regular:∀n,p.2≠0 ∨ n=0 → (rowLaw n p:Measure (X×Draws n Z)) (frontier (E n))=0):
    Tendsto (fun i=>(actualCloud (v i).2).real (selected E (v i).1)) l
      (𝓝 ((actualCloud p.2).real (selected E p.1))) :=by
  simp_rw [selected_series E m]
  have mass:Tendsto (fun i=>( (v i).2.mass:ℝ)) l (𝓝 (p.2.mass:ℝ)):=
    ((NNReal.continuous_coe.comp (FiniteMeasure.continuous_mass.comp continuous_snd)).tendsto p).comp move
  have wt (n:ℕ):Tendsto (fun i=>weight ((v i).2.mass:ℝ) n) l (𝓝 (weight (p.2.mass:ℝ) n)):=((continuous_weight n).tendsto (p.2.mass:ℝ)).comp mass
  let b:ℝ:=p.2.mass+1
  have bound:Summable (fun n:ℕ=>b^n/(n.factorial:ℝ)):=(NormedSpace.expSeries_div_hasSum_exp b).summable
  apply tendsto_tsum_of_dominated_convergence bound
  · intro n
    by_cases live:p.2≠0 ∨ n=0
    · have h:=ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' (row_move move n live) (regular n live)
      exact (wt n).mul ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h)
    · push Not at live
      have zero:weight (p.2.mass:ℝ) n=0:=by simp [weight,live.1,FiniteMeasure.zero_mass,zero_pow live.2]
      rw [zero,zero_mul];have w:=wt n;rw [zero] at w
      apply squeeze_zero (fun i=>mul_nonneg (by unfold weight;positivity) (row_unit E _ n).1) (fun i=>mul_le_of_le_one_right (by unfold weight;positivity) (row_unit E _ n).2) w
  · filter_upwards [mass.eventually (eventually_lt_nhds (show (p.2.mass:ℝ)<b by dsimp [b];linarith))] with i hi n
    have a0:0≤((v i).2.mass:ℝ):=(v i).2.mass.property
    have wn:0≤weight ((v i).2.mass:ℝ) n:=by unfold weight;positivity
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg wn (row_unit E _ n).1)]
    refine (mul_le_of_le_one_right wn (row_unit E _ n).2).trans ?_
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact (mul_le_of_le_one_left (pow_nonneg a0 n) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr a0))).trans (pow_le_pow_left₀ a0 hi.le n)

#print axioms selected_series
#print axioms conditional_selected_limit
end KiwiLean.R404.GPSPoisson
