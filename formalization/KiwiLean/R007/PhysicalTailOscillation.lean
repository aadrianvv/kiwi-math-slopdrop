import KiwiLean.R007.BoltzChunkScales
import KiwiLean.R033.GroupResidualMax
import Mathlib.Probability.Independence.InfinitePi
/-! Deleting the centered path of the last εM letters of a genuine
geometric wing costs O(ε/r²) at tolerance r√M for its every-prefix
fluctuation. This bound does not divide by the small persistence
probability and does not assume a pinned functional CLT. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open MeasureTheory ProbabilityTheory Filter Finset Real KiwiLean.R033
open scoped ENNReal ProbabilityTheory

def physicalExcursion (h:ℕ→ℝ) (hp:∀j,0<h j) (d:ℕ) (v:Fin d→ℕ):ℝ:=
  runAbs (zeroExtend (fun i:Fin d=>h i.val*centeredGeo (expSuccess (h i.val) (hp i.val)) (v i))) d

theorem true_tail_energy (h:ℕ→ℝ) (hp:∀j,0<h j) (d:ℕ):
    let μ:=blockLaw (fun i:Fin d=>expSuccess (h i.val) (hp i.val))
    Integrable (fun v=>(physicalExcursion h hp d v)^2) μ ∧
      (∫v,(physicalExcursion h hp d v)^2 ∂μ)≤4*chunkVariance h hp d:=by
  intro μ
  let p:=fun j=>expSuccess (h j) (hp j)
  let ν:=fun j=>geometricMeasure (p j)
  let Q:=Measure.infinitePi ν
  let D:=fun j (k:ℕ)=>h j*centeredGeo (p j) k
  let a:=fun j (v:ℕ→ℕ)=>D j (v j)
  let H:=fun (v:ℕ→ℕ) (i:Fin d)=>v i.val
  let f:=fun v=>(physicalExcursion h hp d v)^2
  have mD(j:ℕ):Measurable (D j):=measurable_of_countable _
  have ma(j:ℕ):Measurable (a j):=(mD j).comp (measurable_pi_apply j)
  have I:iIndepFun a Q:=iIndepFun_infinitePi (P:=ν) mD
  have J:iIndepFun (fun (i:ℕ) (v:ℕ→ℕ)=>v i) Q:=iIndepFun_infinitePi (P:=ν) (X:=fun _ (k:ℕ)=>k) (fun _=>measurable_id)
  have law (j:ℕ):HasLaw (fun v:ℕ→ℕ=>v j) (ν j) Q:=
    ⟨(measurable_pi_apply j).aemeasurable,Measure.infinitePi_map_eval ν j⟩
  have HL:HasLaw H μ Q:=(J.precomp (g:=fun j:Fin d=>j.val) Fin.val_injective).hasLaw_pi (fun j=>law j.val)
  have A (j:ℕ):HasLaw (a j) (letterLaw (p j) (h j)) Q:=
    (show HasLaw (D j) (letterLaw (p j) (h j)) (ν j) from hasLaw_map (mD j).aemeasurable).fun_comp (law j)
  have centered j:(∫v,a j v ∂Q)=0:=by
    exact ((A j).integral_comp (f:=id) measurable_id.aestronglyMeasurable).trans
      (letter_moments (p j) (expSuccess_ne _ _) (h j)).2.2.2.1
  have a2(j:ℕ):MemLp (a j) 2 Q:=by
    have Z:= (letter_moments (p j) (expSuccess_ne _ _) (h j)).2.1
    have Z2:MemLp (fun x:ℝ=>x) 2 (letterLaw (p j) (h j)):=
      (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).2 Z
    exact (A j).memLp_comp Z2
  have V (j:ℕ):Var[a j;Q]=(letterVariance (p j) (h j):ℝ):=by
    rw [variance_of_integral_eq_zero (ma j).aemeasurable (centered j)]
    exact ((A j).integral_comp (f:=fun x:ℝ=>x^2) (by fun_prop)).trans
      (letter_moments (p j) (expSuccess_ne _ _) (h j)).2.2.2.2.1
  have E(w:ℕ→ℕ):f (H w)=(runAbs (fun j=>a j w) d)^2:=by
    apply congrArg (fun z:ℝ=>z^2)
    apply runAbs_data;intro j hj;simp only [zeroExtend,dite_eq_left hj,H,a,D,p]
  have F:Integrable (fun w=>f (H w)) Q:=by simp_rw [E];exact (runAbs_memLp ma a2 d).integrable_sq
  have mf:Measurable f:=measurable_of_countable _
  refine ⟨by rw [←HL.map_eq];exact (integrable_map_measure mf.aestronglyMeasurable HL.aemeasurable).2 F,?_⟩
  change (∫v,f v ∂μ)≤_
  rw [←HL.integral_comp mf.aestronglyMeasurable]
  change (∫w,f (H w) ∂Q)≤_
  simp_rw [E]
  simpa only [V,chunkVariance,p] using independent_maximal_L2 I ma a2 centered d

/-- The probability estimate pertains to the true finite count vector,
not its Gaussian approximation. In particular set t=r√M and d≤ε M. -/
theorem true_tail_price (h:ℕ→ℝ) (hp:∀j,0<h j) (d:ℕ) (hb:∀j∈range d,h j≤1)
    {t:ℝ} (ht:0<t):
    let μ:=blockLaw (fun i:Fin d=>expSuccess (h i.val) (hp i.val))
    μ.real {v|t≤physicalExcursion h hp d v}≤4*((d:ℝ)*(exp 1)^2)/t^2 := by
  intro μ
  let F:=physicalExcursion h hp d
  have Z:=true_tail_energy h hp d
  have eq:{v|t≤F v}={v|t^2≤F v^2}:=by ext v;exact (sq_le_sq₀ ht.le (runAbs_nonneg _ _)).symm
  rw [eq];apply (le_div_iff₀ (sq_pos_of_pos ht)).mpr
  have M:=mul_meas_ge_le_integral_of_nonneg (μ:=μ) (f:=fun v=>F v^2)
    (Filter.Eventually.of_forall (fun v=>sq_nonneg _)) Z.1 (t^2)
  simpa only [mul_comm (μ.real _)] using M.trans (Z.2.trans (mul_le_mul_of_nonneg_left (chunk_variance_bounds h hp d hb).2 (by norm_num)))

#print axioms true_tail_energy
#print axioms true_tail_price
end KiwiLean.R007.BlockFourier
