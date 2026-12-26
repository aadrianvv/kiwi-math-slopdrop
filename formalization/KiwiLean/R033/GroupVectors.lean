import KiwiLean.R033.GroupStitch
import KiwiLean.R033.FourthGroup
import Mathlib.Probability.HasLawExists
import Mathlib.Logic.Equiv.Fin.Basic
/-! Product group coordinates genuinely concatenate to the original iid
law, and the maximum within a single finite group has its actual fourth
moment. This allows stitching laws, rather than only deterministic paths. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset
open scoped ENNReal MeasureTheory

def flattenGroups {ι κ E:Type*} (x:ι→κ→E) (ij:ι×κ):E:=x ij.1 ij.2

theorem flatten_group_law {ι κ E:Type*} [Fintype ι] [Fintype κ] [MeasurableSpace E]
    (ν:Measure E)[IsProbabilityMeasure ν]:
    MeasurePreserving (flattenGroups (ι:=ι) (κ:=κ) (E:=E))
       (Measure.pi (fun _:ι=>Measure.pi (fun _:κ=>ν))) (Measure.pi (fun _:ι×κ=>ν)):=by
  classical
  let f:=flattenGroups (ι:=ι) (κ:=κ) (E:=E)
  have mf:Measurable f:=Measurable.of_eval (fun j=>(measurable_pi_apply j.2).comp (measurable_pi_apply j.1))
  refine ⟨mf,(Measure.pi_eq (fun s ms=>?_)).symm⟩
  rw [Measure.map_apply mf (MeasurableSet.univ_pi ms)]
  have pre:f ⁻¹' univ.pi s = univ.pi (fun i:ι=>univ.pi (fun j:κ=>s (i,j))):=by
    ext x; simp [f,flattenGroups,Set.mem_pi,Prod.forall]
  rw [pre,Measure.pi_pi]
  simp_rw [Measure.pi_pi]
  exact (Fintype.prod_prod_type (fun j:ι×κ=>ν (s j))).symm

theorem grouped_iid_law {E:Type*} [MeasurableSpace E] {m l:ℕ} (ν:Measure E)[IsProbabilityMeasure ν]:
    MeasurePreserving (fun z:Fin m→Fin l→E=>fun j:Fin (m*l)=>z j.divNat j.modNat)
      (Measure.pi (fun _:Fin m=>Measure.pi (fun _:Fin l=>ν)))
      (Measure.pi (fun _:Fin (m*l)=>ν)):=by
  have e:((MeasurableEquiv.piCongrLeft (fun _:Fin (m*l)=>E) finProdFinEquiv) ∘ flattenGroups)=
      (fun z:Fin m→Fin l→E=>fun j:Fin (m*l)=>z j.divNat j.modNat):=by
    funext z j
    obtain ⟨ij,rfl⟩:=finProdFinEquiv.surjective j
    simp only [Function.comp_apply,MeasurableEquiv.piCongrLeft_apply_apply]
    change z ij.1 ij.2=z (finProdFinEquiv.symm (finProdFinEquiv ij)).1 (finProdFinEquiv.symm (finProdFinEquiv ij)).2
    rw [Equiv.symm_apply_apply]
  rw [←e]
  exact (measurePreserving_piCongrLeft (α:=fun _:Fin (m*l)=>E) (fun _=>ν) finProdFinEquiv).comp
    (flatten_group_law (ι:=Fin m) (κ:=Fin l) ν)

def zeroExtend {n:ℕ} (v:Fin n→ℝ) (i:ℕ):ℝ:=if h:i<n then v ⟨i,h⟩ else 0
theorem zeroExtend_meas {n:ℕ} (i:ℕ):Measurable (fun v:Fin n→ℝ=>zeroExtend v i):=by
  by_cases h:i<n
  · simpa only [zeroExtend,dite_eq_left h] using (measurable_pi_apply (⟨i,h⟩:Fin n) : Measurable (fun v:Fin n→ℝ=>v ⟨i,h⟩))
  · simp only [zeroExtend,dite_eq_right h];exact measurable_const

theorem runAbs_congr_upto {u v:ℕ→ℝ} {n:ℕ} (h:∀j,j<n→u j=v j):runAbs u n=runAbs v n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>
    have sums:pref u (n+1)=pref v (n+1):=Finset.sum_congr rfl (fun j hj=>h j (Finset.mem_range.mp hj))
    change max (runAbs u n) |pref u (n+1)|=max (runAbs v n) |pref v (n+1)|
    rw [sums,ih (fun j jn=>h j (Nat.lt_succ_of_lt jn))]

def finiteRun4 (D:ℝ→ℝ)(n:ℕ)(v:Fin n→ℝ):ℝ:=(runAbs (zeroExtend (fun k:Fin n=>D (v k))) n)^4

theorem finiteRun4_meas (D:ℝ→ℝ)(md:Measurable D)(n:ℕ):Measurable (finiteRun4 D n):=by
  let z:=fun v:Fin n→ℝ=>fun k:Fin n=>D (v k)
  have mz:Measurable z:=Measurable.of_eval (fun k=>md.comp (measurable_pi_apply k))
  have me:Measurable (@zeroExtend n):=Measurable.of_eval (fun j=>zeroExtend_meas j)
  exact ((runAbs_meas n).comp (me.comp mz)).pow_const 4

theorem finiteRun4_sample (D:ℝ→ℝ)(n:ℕ)(v:ℕ→ℝ):
    finiteRun4 D n (fun j:Fin n=>v j.val)=(runAbs (fun j=>D (v j)) n)^4:=by
  unfold finiteRun4
  apply congrArg (fun z:ℝ=>z^4)
  apply runAbs_congr_upto
  intro j hj;simp only [zeroExtend,dite_eq_left hj]

theorem pullback_integrable_of_law {X Y:Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {P:Measure X}{V:Measure Y}{H:X→Y}(law:HasLaw H V P){f:Y→ℝ}(mf:Measurable f)
    (I:Integrable (fun x=>f (H x)) P):Integrable f V:=by
  rw [←law.map_eq]
  exact (integrable_map_measure mf.aestronglyMeasurable law.aemeasurable).2 I

theorem finite_group_max_fourth (ν:Measure ℝ)[IsProbabilityMeasure ν] (n:ℕ) (D:ℝ→ℝ)
    (md:Measurable D)(L:MemLp D 4 ν)(center:(∫x,D x ∂ν)=0)(unit:(∫x,D x^2 ∂ν)=1):
    Integrable (fun v:Fin n→ℝ=>(runAbs (fun j=>if h:j<n then D (v ⟨j,h⟩) else 0) n)^4)
       (Measure.pi (fun _:Fin n=>ν)) ∧
    (∫v:Fin n→ℝ,(runAbs (fun j=>if h:j<n then D (v ⟨j,h⟩) else 0) n)^4 ∂Measure.pi (fun _:Fin n=>ν))≤
      16*((n:ℝ)*(∫x,D x^4 ∂ν)+3*(n:ℝ)^2):=by
  let μ:=fun _:ℕ=>ν
  let P:Measure (ℕ→ℝ):=Measure.infinitePi μ
  let V:=Measure.pi fun _:Fin n=>ν
  let H:=fun (w:ℕ→ℝ)(i:Fin n)=>w i.val
  let a:=fun (j:ℕ)(w:ℕ→ℝ)=>D (w j)
  let X:=fun (j:ℕ)(w:ℕ→ℝ)=>w j
  have law(j:ℕ):HasLaw (X j) ν P:=(measurePreserving_eval_infinitePi μ j).hasLaw
  have ind:iIndepFun X P:=iIndepFun_infinitePi (X:=fun _:ℕ=>(id:ℝ→ℝ)) (fun _=>measurable_id)
  have hl:HasLaw H V P:=(ind.precomp (g:=fun j:Fin n=>j.val) Fin.val_injective).hasLaw_pi (fun j=>law j.val)
  have ia:iIndepFun a P:=iIndepFun_infinitePi (X:=fun _:ℕ=>D) (fun _=>md)
  have am(j:ℕ):Measurable (a j):=md.comp (measurable_pi_apply j)
  have a4(j:ℕ):MemLp (a j) 4 P:=(law j).memLp_comp L
  let f:=finiteRun4 D n
  let raw:=fun w:ℕ→ℝ=>(runAbs (fun j=>a j w) n)^4
  have E:(fun w=>f (H w))=raw:=funext (finiteRun4_sample D n)
  have I:Integrable raw P:=by
    have r:=runAbs_memLp (p:=4) am a4 n
    simpa only [Real.norm_eq_abs,(show Even (4:ℕ) by decide).pow_abs] using r.integrable_norm_pow' (p:=4)
  have I':Integrable (fun w=>f (H w)) P:=E.symm ▸ I
  have F:Integrable f V:=pullback_integrable_of_law hl (finiteRun4_meas D md n) I'
  have bound:(∫w,raw w ∂P)≤16*((n:ℝ)*(∫x,D x^4 ∂ν)+3*(n:ℝ)^2):=
    iid_group_max_fourth ia am a4 (fun j=>((law j).integral_comp md.aestronglyMeasurable).trans center)
      (fun j=>((law j).integral_comp (f:=fun x=>D x^2) (md.pow_const 2).aestronglyMeasurable).trans unit)
      (fun j=>((law j).integral_comp (f:=fun x=>D x^4) (md.pow_const 4).aestronglyMeasurable).le) n
  refine ⟨F,?_⟩
  change (∫v,f v ∂V)≤_
  rw [←hl.integral_comp (finiteRun4_meas D md n).aestronglyMeasurable]
  change (∫w,f (H w) ∂P)≤_
  rw [E]
  exact bound
#print axioms grouped_iid_law
#print axioms finite_group_max_fourth
end KiwiLean.R033
