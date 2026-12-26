import KiwiLean.R033.CltVectorPrice
import KiwiLean.R033.ClipMoment
import KiwiLean.R033.DyadicGroupScales
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
/-! A group of raw coefficients and a group of Gaussian increments on one
space, with the original product laws intact. The scalar group-sum
approximation and the single-letter error now have rates from the original
log moment alone. Neither a smooth coupling oracle nor a fourth moment of
the original coefficient distribution is an input. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real
open scoped ENNReal MeasureTheory Topology
def logEnergy (ν:Measure ℝ) (γ:ℝ):ℝ:=(∫x,momentLoad (fun z:ℝ=>z) γ x ∂ν)/(log 2/8)^γ
def GroupSample (n:ℕ):= (ℝ×(Fin n→ℝ))×(Fin n→ℝ)
instance groupSampleMeas (n:ℕ):MeasurableSpace (GroupSample n):=inferInstanceAs (MeasurableSpace ((ℝ×(Fin n→ℝ))×(Fin n→ℝ)))
theorem dyadic_original_group (ν:Measure ℝ) [IsProbabilityMeasure ν]
    (H:MemLp (fun x:ℝ=>x) 2 ν) (H0:(∫x,x ∂ν)=0) (H2:(∫x,x^2 ∂ν)=1)
    {γ:ℝ} (hg:0<γ) (mom:Integrable (momentLoad (fun x:ℝ=>x) γ) ν):
    ∃C:ℝ,0<C ∧ ∀ᶠ i:ℕ in atTop,∃Z:ℝ→ℝ,Measurable Z ∧ (∫x,Z x ∂ν)=0 ∧
       (∫x,Z x^2 ∂ν)=1 ∧ (∀x,|Z x|≤4*exp (blockLog i)) ∧
       (∫x,(x-Z x)^2 ∂ν)≤6*logEnergy ν γ/((i:ℝ)+1)^γ ∧
       ∃Q:Measure (GroupSample (groupLength i)),IsProbabilityMeasure Q ∧
       MeasurePreserving (fun z:GroupSample (groupLength i)=>z.1.2) Q
         (Measure.pi (fun _:Fin (groupLength i)=>ν)) ∧
       MeasurePreserving Prod.snd Q (Measure.pi (fun _:Fin (groupLength i)=>gaussianReal 0 1)) ∧
       (∫z,(markedStat (groupLength i) Z z.1.2-groupStatistic (groupLength i) z.2)^2 ∂Q)≤C/(meshSize i:ℝ)^2:=by
  let G:=gaussianReal 0 1
  let A:ℝ:=(2:ℝ)^27
  let D:=A+∫z,|z|^3 ∂G
  let M:=A^2
  let C:=1+9*(M+3+(∫z,z^4 ∂G))+6*((4/3:ℝ)*D+3)
  have D0:0≤D:=add_nonneg (by dsimp only [A];positivity) (integral_nonneg (fun _=>by positivity))
  have C0:0<C:=by dsimp only [C,M];positivity
  have grow:Tendsto (fun i:ℕ=>(i:ℝ)+1) atTop atTop:=tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have limit:Tendsto (fun i:ℕ=>logEnergy ν γ/((i:ℝ)+1)^γ) atTop (𝓝 0):=
    tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop hg).comp grow)
  refine ⟨C,C0,?_⟩
  filter_upwards [limit.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<3/8))] with i si
  obtain ⟨Z,mz,bz,m1,m2,m3,m4,loss⟩:=dyadic_standardized_innovation ν H H0 H2 hg.le mom i si.le
  let ξ:=ν.map Z
  let _ : IsProbabilityMeasure ξ:=(Measure.isProbabilityMeasure_map_iff mz.aemeasurable).mpr inferInstance
  have rz:MeasurePreserving Z ν ξ:=⟨mz,rfl⟩
  have e(f:ℝ→ℝ)(mf:Measurable f):(∫z,f z ∂ξ)=∫x,f (Z x) ∂ν:=integral_map mz.aemeasurable mf.aestronglyMeasurable
  have z4:MemLp Z 4 ν:=MemLp.of_bound mz.aestronglyMeasurable _ (ae_of_all _ bz)
  have z4':MemLp (fun z:ℝ=>z) 4 ξ:=(memLp_map_measure_iff aestronglyMeasurable_id mz.aemeasurable).2 z4
  obtain ⟨_,hk,sh,_,size,envelope⟩:=dyadic_group_geometry i
  have hn:0<groupLength i:=by unfold groupLength;positivity
  have ko:1≤(meshSize i:ℝ):=by exact_mod_cast hk
  have bb:4*exp (blockLog i)≤A*(meshSize i:ℝ)^24:=by
    calc _ ≤ 4*((2:ℝ)^25*(meshSize i:ℝ)^24):=mul_le_mul_of_nonneg_left envelope (by norm_num)
         _ = _ :=by dsimp only [A];ring
  have b3:(∫z,|z|^3 ∂ξ)+(∫z,|z|^3 ∂G)≤D*(meshSize i:ℝ)^24:=by
    rw [e (fun z:ℝ=>|z|^3) (by fun_prop)]
    dsimp only [D];rw [add_mul]
    exact add_le_add (m3.trans bb) (le_mul_of_one_le_right (integral_nonneg (fun _=>by positivity)) (one_le_pow₀ ko))
  have b4:(∫z,z^4 ∂ξ)≤M*(groupLength i:ℝ):=by
    rw [e (fun z:ℝ=>z^4) (by fun_prop)]
    have comp: (meshSize i:ℝ)^48≤groupLength i:=(pow_le_pow_right₀ ko (by norm_num:48≤96)).trans (by exact_mod_cast sh)
    calc _ ≤ (A*(meshSize i:ℝ)^24)^2:=m4.trans (pow_le_pow_left₀ (by positivity) bb _)
         _ = M*(meshSize i:ℝ)^48:=by dsimp only [M];ring
         _ ≤ _ :=mul_le_mul_of_nonneg_left comp (sq_nonneg _)
  have eq1:(∫z,z ∂ξ)=0:=(e (fun z:ℝ=>z) measurable_id).trans m1
  have eq2:(∫z,z^2 ∂ξ)=1:=(e (fun z:ℝ=>z^2) (by fun_prop)).trans m2
  obtain ⟨Q,hQ,pQ,qQ,eqQ⟩:=original_vector_dyadic_coupling ν ξ Z rz hn hk z4' eq1 eq2 D0 size b3 b4
  exact ⟨Z,mz,m1,m2,bz,(by simpa only [logEnergy,mul_div_assoc] using loss),Q,hQ,pQ,qQ,eqQ⟩
#print axioms dyadic_original_group
end KiwiLean.R033
