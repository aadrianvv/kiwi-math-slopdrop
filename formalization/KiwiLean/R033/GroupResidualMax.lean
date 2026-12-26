import KiwiLean.R033.GroupVectors
import KiwiLean.R033.MaximalL2
/-! An actual pathwise transfer for arbitrary couplings, using only
the original coefficient marginal. At every dyadic length the cost of
undoing a centered truncation is its per-letter variance times 4n. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset
open scoped ENNReal MeasureTheory ProbabilityTheory

theorem finite_group_max_energy (ν:Measure ℝ)[IsProbabilityMeasure ν] (n:ℕ) (D:ℝ→ℝ)
    (md:Measurable D)(L:MemLp D 2 ν)(center:(∫x,D x ∂ν)=0):
    Integrable (fun v:Fin n→ℝ=>(runAbs (zeroExtend (fun k:Fin n=>D (v k))) n)^2)
       (Measure.pi (fun _:Fin n=>ν)) ∧
    (∫v:Fin n→ℝ,(runAbs (zeroExtend (fun k:Fin n=>D (v k))) n)^2 ∂Measure.pi (fun _:Fin n=>ν))
        ≤4*(n:ℝ)*(∫x,D x^2 ∂ν):=by
  obtain ⟨Ω,mΩ,P,X,ma,law,ind,p⟩:=exists_iid ℕ ν
  let _:=mΩ
  let _:=p
  let V:=Measure.pi fun _:Fin n=>ν
  let H:=fun w (i:Fin n)=>X i.val w
  have Hlaw:HasLaw H V P:=(ind.precomp (g:=fun j:Fin n=>j.val) Fin.val_injective).hasLaw_pi (fun j=>law j.val)
  let a:=fun j=>D ∘ X j
  have ia:iIndepFun a P:=ind.comp (fun _=>D) (fun _=>md)
  have am(j:ℕ):Measurable (a j):=md.comp (ma j)
  have a2(j:ℕ):MemLp (a j) 2 P:=(law j).memLp_comp L
  let f:=fun v:Fin n→ℝ=>(runAbs (zeroExtend (fun k:Fin n=>D (v k))) n)^2
  let T:=fun (v:Fin n→ℝ)(k:Fin n)=>D (v k)
  have mT:Measurable T:=Measurable.of_eval (fun k=>md.comp (measurable_pi_apply k))
  have mZ:Measurable (@zeroExtend n):=Measurable.of_eval (fun j=>zeroExtend_meas j)
  have mf:Measurable f:=((runAbs_meas n).comp (mZ.comp mT)).pow_const 2
  have e(w:Ω):f (H w)=(runAbs (fun j=>a j w) n)^2:=by
    apply congrArg (fun z:ℝ=>z^2)
    apply runAbs_data
    intro j hj;simp only [zeroExtend,dite_eq_left hj,H,a,Function.comp_apply]
  have F:Integrable (fun w=>f (H w)) P:=by
    simp_rw [e];exact (runAbs_memLp am a2 n).integrable_sq
  have FI:Integrable f V:=by rw [←Hlaw.map_eq];exact (integrable_map_measure mf.aestronglyMeasurable Hlaw.aemeasurable).2 F
  refine ⟨FI,?_⟩
  change (∫v,f v ∂V)≤_
  rw [←Hlaw.integral_comp mf.aestronglyMeasurable]
  change (∫w,f (H w) ∂P)≤_
  simp_rw [e]
  have z(j:ℕ):P[a j]=0:=((law j).integral_comp md.aestronglyMeasurable).trans center
  have var(j:ℕ):Var[a j;P]=∫x,D x^2 ∂ν:=by
    rw [variance_of_integral_eq_zero (am j).aemeasurable (z j)]
    exact (law j).integral_comp (f:=fun x=>D x^2) (md.pow_const 2).aestronglyMeasurable
  simpa only [var,sum_const,card_range,nsmul_eq_mul,mul_assoc] using independent_maximal_L2 ia am a2 z n

theorem combine_run_errors (u v t:ℕ→ℝ) (n:ℕ):
    (runAbs (fun j=>u j-v j) n)^2 ≤2*(runAbs (fun j=>u j-t j) n)^2+2*(runAbs (fun j=>t j-v j) n)^2:=by
  obtain ⟨j,hj,H⟩:=runAbs_witness (fun k=>u k-v k) n
  let A:=runAbs (fun k=>u k-t k) n
  let B:=runAbs (fun k=>t k-v k) n
  have E:pref (fun k=>u k-v k) j=pref (fun k=>u k-t k) j+pref (fun k=>t k-v k) j:=by
    simp only [pref,sum_sub_distrib];ring
  have S:|pref (fun k=>u k-v k) j|≤A+B:=by
    rw [E];exact (abs_add_le ..).trans (add_le_add (pref_le_runAbs _ hj) (pref_le_runAbs _ hj))
  have C:=pow_le_pow_left₀ (abs_nonneg _) S 2
  rw [H]
  nlinarith only [C,sq_nonneg (A-B)]
#print axioms finite_group_max_energy
#print axioms combine_run_errors
end KiwiLean.R033
