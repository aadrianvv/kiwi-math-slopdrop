import KiwiLean.R404.Dec23GPSPoissonVoid

/-! Quadratic multiple-hit price for the true Poisson count/iid sampler.
The two samples at zero and half price suffice. No point-process moment
or uniqueness theorem is assumed. -/
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Set Function
open scoped ENNReal NNReal Topology BoundedContinuousFunction BigOperators Classical
namespace KiwiLean.R404.GPSPoisson

variable {Z:Type*} [MeasurableSpace Z]
def discount (A:Set Z) (z:Z):ℝ:=if z∈A then 1/2 else 1
def hits (A:Set Z) (c:Cloud Z):Finset (Finset.range c.1):=Finset.univ.filter (fun j=>c.2 j.val∈A)
def repeated (A:Set Z):Set (Cloud Z):={c|∃a∈hits A c,∃b∈hits A c,a≠b}

omit [MeasurableSpace Z] in
private theorem half_power (A:Set Z) (c:Cloud Z):
    sampleRead (discount A) c=(1/2:ℝ)^(hits A c).card := by
  change (∏j : Finset.range c.1,if c.2 j.val∈A then (1/2:ℝ) else 1)=_
  rw [Finset.prod_ite];simp [hits]

theorem repeated_meas (A:Set Z) (m:MeasurableSet A):MeasurableSet (repeated A) := by
  have E:repeated A=(sampleRead (discount A)) ⁻¹' Iic (1/4:ℝ):=by
    ext c
    change (∃a∈hits A c,∃b∈hits A c,a≠b) ↔ sampleRead _ c≤1/4
    rw [←Finset.one_lt_card,half_power]
    generalize (hits A c).card=k
    cases k with
    | zero=>norm_num
    | succ k=>
      cases k with
      | zero=>norm_num
      | succ k=>
        constructor
        · intro _;exact (pow_le_pow_of_le_one (by norm_num: (0:ℝ)≤1/2) (by norm_num)
            (by omega: 2≤k+1+1)).trans_eq (by norm_num)
        · intro _;omega
  exact E ▸ (sample_meas (Measurable.ite m measurable_const measurable_const)) measurableSet_Iic

variable [Nonempty Z]

private theorem half_expected (μ:FiniteMeasure Z) (A:Set Z) (m:MeasurableSet A):
    (∫c,sampleRead (discount A) c ∂actualCloud μ)=Real.exp (-((μ:Measure Z).real A/2)) := by
  have unit (z:Z):discount A z∈Icc (0:ℝ) 1:=by by_cases h:z∈A <;> norm_num [discount,h]
  have H:=sample_kernel (h:=discount A) μ.normalize μ.mass (Measurable.ite m measurable_const measurable_const) unit
  have d:discount A=fun z=>1-((A.indicator (1:Z→ℝ)) z)/2:=by funext z;by_cases h:z∈A <;> norm_num [h,discount]
  have e:(∫z,discount A z ∂(μ.normalize:Measure Z))=1-(μ.normalize:Measure Z).real A/2:=by
    rw [d]
    calc
      _=(∫_:Z,(1:ℝ) ∂(μ.normalize:Measure Z))-(∫z,(A.indicator (1:Z→ℝ)) z/2 ∂(μ.normalize:Measure Z)):=
        integral_sub (integrable_const _) (((integrable_const (1:ℝ)).indicator m).div_const _)
      _= _:=by rw [integral_const,probReal_univ,one_smul,integral_div,integral_indicator_one m]
  have mass:(μ:Measure Z)=μ.mass • (μ.normalize:Measure Z):=
    congrArg (fun q:FiniteMeasure Z=>(q:Measure Z)) μ.self_eq_mass_smul_normalize
  rw [actualCloud,H,e];congr 1
  conv_rhs=>rw [mass,measureReal_nnreal_smul_apply]
  ring

omit [MeasurableSpace Z] [Nonempty Z] in
private theorem is_empty (A:Set Z) (c:Cloud Z):(hits A c).card=0 ↔ c∈avoids A := by
  constructor
  · intro no j hj inside
    have mem:(⟨j,Finset.mem_range.mpr hj⟩:Finset.range c.1)∈hits A c:=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,inside⟩
    rw [Finset.card_eq_zero.mp no] at mem
    exact Finset.notMem_empty _ mem
  · intro h
    apply Finset.card_eq_zero.mpr
    exact Finset.filter_eq_empty_iff.mpr (fun j _=>h j (Finset.mem_range.mp j.property))

omit [MeasurableSpace Z] [Nonempty Z] in
private theorem repeat_point (A:Set Z) (c:Cloud Z):
    (repeated A).indicator (1:Cloud Z→ℝ) c ≤
      2*((avoids A).indicator 1 c-2*sampleRead (discount A) c+1) := by
  rw [half_power]
  have rep:c∈repeated A ↔ 1<(hits A c).card:=Finset.one_lt_card.symm
  have avoid:=is_empty A c
  generalize eq:(hits A c).card=k at *
  cases k with
  | zero=>norm_num [indicator_of_mem (avoid.mp rfl),indicator_of_notMem (fun a=>by have:=rep.mp a;omega : c∉repeated A)]
  | succ k=>
    have no:c∉avoids A:=fun a=>by have:=avoid.mpr a;omega
    cases k with
    | zero=>norm_num [indicator_of_notMem no,indicator_of_notMem (fun a=>by have:=rep.mp a;omega : c∉repeated A)]
    | succ k=>
      rw [indicator_of_notMem no,indicator_of_mem (rep.mpr (by omega))]
      have bd:=(pow_le_pow_of_le_one (by norm_num:(0:ℝ)≤1/2) (by norm_num) (by omega:2≤k+1+1))
      have c2:(1/2:ℝ)^2=1/4:=by norm_num
      change 1≤2*(0-2*(1/2:ℝ)^(k+1+1)+1)
      linarith only [bd,c2]

theorem quadratic_cell_price (μ:FiniteMeasure Z) (A:Set Z) (m:MeasurableSet A):
    (actualCloud μ).real (repeated A) ≤ (μ:Measure Z).real A ^ 2/2 := by
  let P:=actualCloud μ
  have V:Integrable ((avoids A).indicator (1:Cloud Z→ℝ)) P:=(integrable_const 1).indicator (measurable_avoids A m)
  have D:Integrable (sampleRead (discount A)) P:=by
    apply (integrable_const (μ:=P) (1:ℝ)).mono' (sample_meas (Measurable.ite m measurable_const measurable_const)).aestronglyMeasurable
    apply Eventually.of_forall
    intro c;change ‖sampleRead (discount A) c‖≤1;rw [half_power,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have I:Integrable ((repeated A).indicator (1:Cloud Z→ℝ)) P:=(integrable_const 1).indicator (repeated_meas A m)
  have h:=integral_mono I (((V.sub (D.const_mul 2)).add (integrable_const 1)).const_mul 2) (repeat_point A)
  change (∫c,(repeated A).indicator (1:Cloud Z→ℝ) c ∂P)≤∫c,2*(((avoids A).indicator 1 c-2*sampleRead (discount A) c)+1) ∂P at h
  have split:(∫c,((avoids A).indicator 1 c-2*sampleRead (discount A) c)+1 ∂P)=
      (∫c,((avoids A).indicator 1 c-2*sampleRead (discount A) c) ∂P)+(∫_:Cloud Z,(1:ℝ) ∂P):=
    integral_add (V.sub (D.const_mul 2)) (integrable_const 1)
  have cut:(∫c,(avoids A).indicator 1 c-2*sampleRead (discount A) c ∂P)=
      (∫c,(avoids A).indicator 1 c ∂P)-(∫c,2*sampleRead (discount A) c ∂P):=integral_sub V (D.const_mul 2)
  rw [integral_indicator_one (repeated_meas A m),integral_const_mul,split,cut,integral_const_mul,
    integral_indicator_one (measurable_avoids A m),integral_const,probReal_univ,one_smul] at h
  let a:=(μ:Measure Z).real A/2
  have ex:Real.exp (-(μ:Measure Z).real A)=Real.exp (-a)^2:=by rw [sq,←Real.exp_add];congr 1;dsimp [a];ring
  have v:0≤1-Real.exp (-a):=sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by dsimp [a];exact neg_nonpos.mpr (div_nonneg measureReal_nonneg (by norm_num))))
  have w:1-Real.exp (-a)≤a:=by linarith only [Real.add_one_le_exp (-a)]
  have price:=sq_le_sq' (by linarith only [v,w]: -a≤1-Real.exp (-a)) w
  rw [show P.real (avoids A)=_ from actual_void μ A m,show (∫c,sampleRead (discount A) c ∂P)=_ from half_expected μ A m,ex] at h
  change P.real (repeated A)≤2*(Real.exp (-a)^2-2*Real.exp (-a)+1) at h
  change P.real (repeated A)≤(μ:Measure Z).real A^2/2
  have eq:(μ:Measure Z).real A=2*a:=by dsimp [a];ring
  rw [eq];nlinarith only [h,price]

#print axioms quadratic_cell_price
end KiwiLean.R404.GPSPoisson
