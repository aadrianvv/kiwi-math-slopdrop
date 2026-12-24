import KiwiLean.R033.MultipleWallPrice
import Mathlib.MeasureTheory.Constructions.Pi
/-! Genuine multi-block conditional section bound. Independent fresh
restrictions give exactly a product of ordinary block probabilities;
the event being conditioned on is the rare continuum survival event. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.Gauss
open scoped ENNReal
theorem conditional_kac_block_family {η:ℝ} (hη:0<η) : ∃ K A:ℝ,0≤K ∧ 0<A ∧
  ∀ {a b:ℝ},0<a→2*a≤b→∀(Q:PathLaw (windowKernel a b)) (S:Set ℝ),S.Nonempty→
    (∀x∈S,a≤exp x ∧ exp x≤b)→∀(k:ℝ→ℝ),Continuous k→(∀x∈S,0≤k x)→
    ∀{ι W Y:Type}[Fintype ι][MeasurableSpace W][MeasurableSpace Y]
    (μ:Measure W)(ν:ι→Measure Y)[IsProbabilityMeasure μ][∀i,IsProbabilityMeasure (ν i)]
    (F:W×(ι→Y)→Q.Ω),MeasurePreserving F (μ.prod (Measure.pi ν)) Q.μ→
    ∀(H:ι→Y→ℝ) (c D:ι→ℝ), (∀i y,0≤H i y)→(∀i,0≤D i)→
    (∀w v u t,t∈S→Q.X t (F (w,u))-Q.X t (F (w,v)) ≤ pricedWall η Finset.univ (fun i=>H i (v i)+H i (u i)) c t)→
    ∀v:ι→Y,μ.real {w|F (w,v)∈below Q.X S k}*(∏i,(ν i).real {y|H i y≤D i})≤
      (∏i,(A*(1+(H i (v i)+D i))^K))*Q.μ.real (below Q.X S k):=by
  classical
  obtain ⟨K,A,k0,a0,M⟩:=multiple_kac_wall_price hη
  refine ⟨K,A,k0,a0,?_⟩
  intro a b ha hab Q S ne band k ck hk ι W Y _ _ _ μ ν _ _ F law H c D hn dn rep v
  let V:=Measure.pi ν
  let Dv:=fun i=>H i (v i)+D i
  let g:=fun t=>k t+pricedWall η Finset.univ Dv c t
  have cg:Continuous g:=ck.add (pricedWall_cont η Finset.univ Dv c)
  let fresh:=Set.pi (Set.univ:Set ι) (fun i=>{y:Y|H i y≤D i})
  have mass:V.real fresh=∏i,(ν i).real {y|H i y≤D i}:=by
    simp only [V,fresh,measureReal_def,Measure.pi_pi,ENNReal.toReal_prod]
  have incl:({w|F (w,v)∈below Q.X S k} ×ˢ fresh)⊆F ⁻¹' below Q.X S g:=by
    intro z hz t ht
    obtain ⟨outside,f⟩:=hz
    have old:=outside t ht
    have diff:=rep z.1 v z.2 t ht
    have order:pricedWall η Finset.univ (fun i=>H i (v i)+H i (z.2 i)) c t≤pricedWall η Finset.univ Dv c t:=by
      apply Finset.sum_le_sum
      intro i _
      have fi:H i (z.2 i)≤D i:=f i (Set.mem_univ _)
      exact mul_le_mul_of_nonneg_right (show H i (v i)+H i (z.2 i)≤Dv i by dsimp only [Dv];linarith only [fi]) (exp_pos _).le
    dsimp only [g];linarith only [old,diff,order]
  rw [←mass,←measureReal_prod_prod]
  apply (measureReal_mono incl).trans
  have EQ:=congrArg ENNReal.toReal (law.measure_preimage (window_below_meas Q S ne cg).nullMeasurableSet)
  exact EQ.trans_le (M ha hab Q S ne band Finset.univ Dv c (fun i=>add_nonneg (hn i _) (dn i)) k ck hk)
#print axioms conditional_kac_block_family
end KiwiLean.R033
