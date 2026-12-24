import KiwiLean.R033.ActualDyadicGroup
import KiwiLean.R033.GroupResidual
/-! Remove the clipped coefficient in the group endpoint itself: this
is a genuine coupling of raw iid vectors and Gaussian vectors with the
original logarithmic second-moment rate. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset
open scoped ENNReal MeasureTheory Topology

theorem statistic_lp {Y:Type*} [MeasurableSpace Y]{P:Measure Y} (n:ℕ) (X:Fin n→Y→ℝ)
    {p:ℝ≥0∞}(lp:∀j,MemLp (X j) p P):
    MemLp (fun w=>groupStatistic n (fun j=>X j w)) p P:=by
  have H:MemLp (∑j:Fin n,X j) p P:=memLp_finsetSum' _ (fun j _=>lp j)
  simpa only [groupStatistic,div_eq_mul_inv,Finset.sum_apply,Pi.mul_apply,Pi.smul_apply] using
    H.mul_const (√(n:ℝ))⁻¹

theorem raw_group_compare (ν:Measure ℝ) [IsProbabilityMeasure ν] {n:ℕ}(hn:0<n)(Z:ℝ→ℝ)
    (mz:Measurable Z)(x2:MemLp (fun x:ℝ=>x) 2 ν)(z2:MemLp Z 2 ν)
    (mX:(∫x,x ∂ν)=0)(mZ:(∫x,Z x ∂ν)=0) (Q:Measure (GroupSample n)) [IsProbabilityMeasure Q]
    (pQ:MeasurePreserving (fun z:GroupSample n=>z.1.2) Q (Measure.pi (fun _:Fin n=>ν)))
    (qQ:MeasurePreserving (fun z:GroupSample n=>z.2) Q (Measure.pi (fun _:Fin n=>gaussianReal 0 1))):
    (∫z,(groupStatistic n z.1.2-groupStatistic n z.2)^2 ∂Q)≤
    2*(∫x,(x-Z x)^2 ∂ν)+2*(∫z,(markedStat n Z z.1.2-groupStatistic n z.2)^2 ∂Q):=by
  let G:=gaussianReal 0 1
  let r:=fun z:GroupSample n=>groupStatistic n z.1.2
  let t:=fun z:GroupSample n=>markedStat n Z z.1.2
  let g:=fun z:GroupSample n=>groupStatistic n z.2
  have phys(j:Fin n):MeasurePreserving (fun z:GroupSample n=>z.1.2 j) Q ν:=
    (measurePreserving_eval _ j).comp pQ
  have norm(j:Fin n):MeasurePreserving (fun z:GroupSample n=>z.2 j) Q G:=
    (measurePreserving_eval _ j).comp qQ
  have R:MemLp r 2 Q:=statistic_lp n _ (fun j=>x2.comp_measurePreserving (phys j))
  have T:MemLp t 2 Q:=statistic_lp n _ (fun j=>z2.comp_measurePreserving (phys j))
  have B:MemLp g 2 Q:=statistic_lp n _ (fun j=>(show MemLp (fun z:ℝ=>z) 2 G from memLp_id_gaussianReal' 2 (by norm_num)).comp_measurePreserving (norm j))
  let D:=fun v:Fin n→ℝ=>(groupStatistic n v-markedStat n Z v)^2
  have md:Measurable D:=((groupStatistic_meas n).sub ((groupStatistic_meas n).comp
    (Measurable.of_eval (fun j=>mz.comp (measurable_pi_apply j))))).pow_const _
  have E:(∫z,(r z-t z)^2 ∂Q)=∫x,(x-Z x)^2 ∂ν:=
    (pQ.hasLaw.integral_comp (f:=D) md.aestronglyMeasurable).trans (raw_group_residual ν hn Z mz x2 z2 mX mZ)
  have Rt:Integrable (fun z=>(r z-t z)^2) Q:=(R.sub T).integrable_sq
  have Tg:Integrable (fun z=>(t z-g z)^2) Q:=(T.sub B).integrable_sq
  have rg:Integrable (fun z=>(r z-g z)^2) Q:=(R.sub B).integrable_sq
  calc _ ≤ ∫z,2*(r z-t z)^2+2*(t z-g z)^2 ∂Q:=by
            apply integral_mono rg ((Rt.const_mul 2).add (Tg.const_mul 2))
            intro z;change (r z-g z)^2 ≤ 2*(r z-t z)^2+2*(t z-g z)^2
            nlinarith only [sq_nonneg (r z-2*t z+g z)]
       _ = _ :=by rw [integral_add (Rt.const_mul 2) (Tg.const_mul 2),integral_const_mul,integral_const_mul,E]

theorem raw_dyadic_group (ν:Measure ℝ) [IsProbabilityMeasure ν]
    (H:MemLp (fun x:ℝ=>x) 2 ν) (H0:(∫x,x ∂ν)=0) (H2:(∫x,x^2 ∂ν)=1)
    {γ:ℝ} (hg:0<γ) (mom:Integrable (momentLoad (fun x:ℝ=>x) γ) ν):
    ∃C:ℝ,0<C ∧ ∀ᶠ i:ℕ in atTop,∃Q:Measure (GroupSample (groupLength i)),IsProbabilityMeasure Q ∧
       MeasurePreserving (fun z:GroupSample (groupLength i)=>z.1.2) Q (Measure.pi (fun _:Fin (groupLength i)=>ν)) ∧
       MeasurePreserving Prod.snd Q (Measure.pi (fun _:Fin (groupLength i)=>gaussianReal 0 1)) ∧
       (∫z,(groupStatistic (groupLength i) z.1.2-groupStatistic (groupLength i) z.2)^2 ∂Q)
           ≤12*logEnergy ν γ/((i:ℝ)+1)^γ+2*C/(meshSize i:ℝ)^2:=by
  obtain ⟨C,c0,J⟩:=dyadic_original_group ν H H0 H2 hg mom
  refine ⟨C,c0,?_⟩
  filter_upwards [J] with i h
  obtain ⟨Z,mz,z0,_,bz,loss,Q,hQ,pQ,qQ,rate⟩:=h
  let _ : IsProbabilityMeasure Q:=hQ
  have z2:MemLp Z 2 ν:=MemLp.of_bound mz.aestronglyMeasurable _ (ae_of_all _ bz)
  have pos:0<groupLength i:=by unfold groupLength;positivity
  have h:=raw_group_compare ν pos Z mz H z2 H0 z0 Q pQ qQ
  refine ⟨Q,hQ,pQ,qQ,h.trans ?_⟩
  calc _ ≤ 2*(6*logEnergy ν γ/((i:ℝ)+1)^γ)+2*(C/(meshSize i:ℝ)^2) :=
          add_le_add (mul_le_mul_of_nonneg_left loss (by norm_num)) (mul_le_mul_of_nonneg_left rate (by norm_num))
       _ = _ := by ring
#print axioms raw_dyadic_group
end KiwiLean.R033
