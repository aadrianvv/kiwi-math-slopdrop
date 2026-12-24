import KiwiLean.R033.EndpointCapProbability
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! No density of the coefficient law is needed. Under only a centered unit
second moment and independence with identical distribution, a fixed
O(1/n) endpoint cap has uniformly positive strict-survival probability as
n grows. Constants can be chosen independently of the coefficient law. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Finset MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal ProbabilityTheory Topology
variable {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
  {a:ℕ→Ω→ℝ}

def endpointMass : ℝ := (gaussianReal 0 1).real (Ioi 1)

theorem endpointMass_pos : 0<endpointMass := by
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  intro h
  have b:volume (Ioi (1:ℝ))=0:=gaussianReal_absolutelyContinuous' 0 (by norm_num : (1:NNReal)≠0) h
  simp at b

theorem endpoint_tail_limit (ind:iIndepFun a μ) (iid:∀i,IdentDistrib (a i) (a 0) μ μ)
    (M:μ[a 0]=0) (V:Var[a 0;μ]=1) :
    Tendsto (fun n:ℕ=>μ.real {ω|sqrt ((n:ℝ)+1) < (kac (n+1) (fun j=>a j ω)).eval 1})
      atTop (𝓝 endpointMass) := by
  let N:=gaussianReal 0 1
  let Z (d:ℕ) (ω:Ω):ℝ:=(sqrt d)⁻¹*(∑i∈range d, a i ω)
  have E:μ[a 0 ^ 2]=1:=by
    rw [←V,variance_of_integral_eq_zero (iid 0).aemeasurable_fst M]
    rfl
  have C:=tendstoInDistribution_inv_sqrt_mul_sum (Y:=id) (P':=N) HasLaw.id M E ind iid
  let : NullSingletonClass N:=nullSingletonClass_gaussianReal (by norm_num)
  have HN: (N.map id) (frontier (Ioi (1:ℝ)))=0:=by simp
  have T:=ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' C.tendsto HN
  change Tendsto (fun n=>μ.map (Z n) (Ioi 1)) atTop (𝓝 ((N.map id) (Ioi 1))) at T
  rw [Measure.map_id] at T
  have T':Tendsto (fun n:ℕ=>(μ.map (Z n)).real (Ioi 1)) atTop (𝓝 endpointMass):=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp T
  apply (T'.comp (tendsto_add_atTop_nat 1)).congr'
  filter_upwards with n
  change (μ.map (Z (n+1))).real (Ioi 1)=_
  rw [map_measureReal_apply_of_aemeasurable (C.forall_aemeasurable _) measurableSet_Ioi]
  apply congrArg μ.real
  ext ω
  have h:sqrt ((n:ℝ)+1)>0:=by positivity
  change 1 < (sqrt (n+1:ℕ))⁻¹ * (∑i∈range (n+1), a i ω) ↔ _
  rw [Nat.cast_add_one,inv_mul_eq_div,lt_div_iff₀ h,one_mul]
  simp [kac_eval]

theorem iid_positive_endpoint_cap (ind:iIndepFun a μ) (iid:∀i,IdentDistrib (a i) (a 0) μ μ)
    (H:∀j,MemLp (a j) 2 μ) (M:∀j,μ[a j]=0) (V:∀j,Var[a j;μ]=1) :
    ∀ᶠ n:ℕ in atTop, endpointMass/4 ≤
      μ.real (positiveCap n ((endpointMass/8)/((n:ℝ)+1)) a) := by
  have p:=endpointMass_pos
  have u:endpointMass≤1:=measureReal_le_one
  have tail:= (endpoint_tail_limit ind iid (M 0) (V 0)).eventually (lt_mem_nhds (show endpointMass/2<endpointMass by linarith))
  filter_upwards [tail] with n hn
  let r:ℝ:=(endpointMass/8)/((n:ℝ)+1)
  have hr:0≤r:=by dsimp [r];positivity
  have ez:r*((n:ℝ)+1)=endpointMass/8:=div_mul_cancel₀ _ (by positivity)
  have bz:r*n≤endpointMass/8:=by nlinarith
  have cz:r*n<1:=by linarith
  have m:=endpoint_probability_transfer n (b:=1) hr cz zero_lt_one ind H M V
  simp only [one_mul] at m
  have cost:r*n/(1-r*n)≤endpointMass/4:=by
    apply (div_le_iff₀ (sub_pos.mpr cz)).2
    nlinarith [mul_nonneg p.le (show 0≤1/2-r*n by linarith)]
  change endpointMass/2 < μ.real {ω|sqrt ((n:ℝ)+1) < (kac (n+1) (fun j=>a j ω)).eval 1} at hn
  linarith

#print axioms endpoint_tail_limit
#print axioms iid_positive_endpoint_cap
end KiwiLean.R033

