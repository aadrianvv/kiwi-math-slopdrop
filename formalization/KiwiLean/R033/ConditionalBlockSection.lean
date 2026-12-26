import KiwiLean.R033.ContinuousWallPrice
/-! Change a single independently sampled noise block in a genuine Kac window.
The estimate is a bound on the actual conditional density (a section of the
survival event), not an absolute error. It applies to any product realization
whose block replacement has the specified deterministic exponential envelope.
No assumption of independence conditioned on survival is made. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.Gauss
open scoped ENNReal Topology
theorem window_below_meas {a b:ℝ} (Q:PathLaw (windowKernel a b)) (S:Set ℝ) (ne:S.Nonempty)
    {k:ℝ→ℝ} (ck:Continuous k):MeasurableSet (below Q.X S k):=by
  let := ne.to_subtype
  obtain ⟨z,hz⟩:=TopologicalSpace.exists_dense_seq (↥S)
  have E:below Q.X S k={w|∀i:ℕ,Q.X (z i) w≤k (z i)}:=by
    ext w
    constructor
    · exact fun g i=>g _ (z i).2
    · intro h x hx
      exact hz.induction_on (p:=fun v=>Q.X v w≤k v) ⟨x,hx⟩
        (isClosed_le ((Q.cont w).comp continuous_subtype_val) (ck.comp continuous_subtype_val)) h
  rw [E,ofPred_forall]
  exact MeasurableSet.iInter (fun i=>measurableSet_le (Q.meas _) measurable_const)

theorem conditional_kac_block_section {η:ℝ} (hη:0<η) : ∃ K A:ℝ,0≤K ∧ 0<A ∧
  ∀ {a b:ℝ},0<a→2*a≤b→∀(Q:PathLaw (windowKernel a b)) (S:Set ℝ),S.Nonempty→
    ∀(k:ℝ→ℝ),Continuous k→(∀x∈S,a≤exp x ∧ exp x≤b)→(∀x∈S,0≤k x)→
    ∀{W V:Type}[MeasurableSpace W][MeasurableSpace V](μ:Measure W)(ν:Measure V)
    [IsProbabilityMeasure μ][IsProbabilityMeasure ν] (F:W×V→Q.Ω),MeasurePreserving F (μ.prod ν) Q.μ →
    ∀(H:V→ℝ) (s:ℝ), (∀v,0≤H v) →
    (∀w v u t,t∈S→Q.X t (F (w,u))-Q.X t (F (w,v)) ≤ (H v+H u)*exp (-η*|t-s|))→
    ∀ {D:ℝ},0≤D→∀v:V,
    μ.real {w|F (w,v)∈below Q.X S k}*ν.real {u|H u≤D}
    ≤ (A*(1+(H v+D))^K)*Q.μ.real (below Q.X S k) :=by
  obtain ⟨K,A,k0,a0,M⟩:=continuous_kac_wall_price hη
  refine ⟨K,A,k0,a0,?_⟩
  intro a b ha hab Q S ne k ck band hk W V _ _ μ ν _ _ F law H s hn rep D hd v
  let g:=fun t:ℝ=>k t+(H v+D)*exp (-η*|t-s|)
  have cg:Continuous g:=by dsimp only [g];fun_prop
  have incl:({w|F (w,v)∈below Q.X S k} ×ˢ {u|H u≤D})⊆F ⁻¹' below Q.X S g:=by
    intro z hz t ht
    obtain ⟨outside,fresh⟩:=hz
    have old:=outside t ht
    have diff:=rep z.1 v z.2 t ht
    have ord:=mul_le_mul_of_nonneg_right (add_le_add_left fresh (H v)) (exp_pos (-η*|t-s|)).le
    dsimp only [g]
    linarith only [old,diff,ord]
  rw [←measureReal_prod_prod]
  apply (measureReal_mono incl).trans
  have EQ:=congrArg ENNReal.toReal (law.measure_preimage (window_below_meas Q S ne cg).nullMeasurableSet)
  exact EQ.trans_le (M ha hab Q S ne k ck s (add_nonneg (hn v) hd) band hk)
#print axioms conditional_kac_block_section
end KiwiLean.R033
