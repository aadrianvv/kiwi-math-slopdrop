import KiwiLean.R033.WindowChainInput
import KiwiLean.R033.DyadPathCore
import KiwiLean.R033.SectionInput
/-! Genuine joint local domination of all blocks in a prescribed
dyadic prefix, with the remaining continuum survival event kept, not
estimated by one. No independent-noise reconstruction or pathwise
replacement assumption is made. The polynomial in each height does
not depend on the number, positions or size of the blocks. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal

theorem brownian_prefix_sections (F:FBM.{0} (1/2)) (chain:WindowChainInput)
    (truePrice:∃K A:ℝ,0≤K ∧ 0<A ∧ FamilySectionInput (1/2) K A):
    ∃K A:ℝ,0≤K ∧ 0<A ∧ ∀{q b:ℝ}(pos:0<q),2*q≤b→∀(n:ℕ)(R:PathLaw (windowKernel (liteStart q n) b))
    (S:Set ℝ),S.Nonempty→(∀x∈S,q≤exp x ∧ exp x≤b)→∀k:ℝ→ℝ,Continuous k→(∀x∈S,0≤k x)→
    ∀D:Fin n→ℝ,(∀i,0≤D i)→∀v:Fin n→F.Ω,
    (R.μ.real {w|∀t∈S,liteChainRead F pos n R v w t≤k t})*
        ∏i,F.μ.real {u|liteWeightedHeight (q:=q) F i.val u≤D i} ≤
      (∏i,A*(1+(liteWeightedHeight (q:=q) F i.val (v i)+D i))^K)*
        ((Measure.pi (fun _:Fin n=>F.μ)).prod R.μ).real {z|∀t∈S,liteChainRead F pos n R z.1 z.2 t≤k t}:=by
  obtain ⟨K,A,k0,a0,M⟩:=truePrice
  refine ⟨K,A,k0,a0,?_⟩
  intro q b pos cap n R S ne range k ck hk D d0 v
  obtain ⟨Q,T,MT,get⟩:=chain n (liteStart q) (liteNoise F pos) R
  let V:=Measure.pi fun _:Fin n=>F.μ
  let f:=fun z:R.Ω×(Fin n→F.Ω)=>T (z.2,z.1)
  have law:MeasurePreserving f (R.μ.prod V) Q.μ:=MT.comp Measure.measurePreserving_swap
  let H:=fun i:Fin n=>liteWeightedHeight (q:=q) F i.val
  have hn(i:Fin n)(w:F.Ω):0≤H i w:=mul_nonneg (sqrt_nonneg _) (liteHeightNonneg _ _ _)
  let c:=fun i:Fin n=>log (liteStart q i.val)
  have re(w:R.Ω)(z u:Fin n→F.Ω)(t:ℝ)(_ht:t∈S):Q.X t (f (w,u))-Q.X t (f (w,z))≤
      (∑i,(H i (z i)+H i (u i))*exp (-(1/2:ℝ)*|t-c i|)):=by
    simp only [f,get,add_sub_add_right_eq_sub,←Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro i _
    have U:=liteFieldProfile F pos i.val (u i) t
    have Z:=liteFieldProfile F pos i.val (z i) t
    change _≤(H i (z i)+H i (u i))*exp (-(1/2:ℝ)*|t-c i|)
    dsimp only [c,H];nlinarith only [U,Z,le_abs_self ((liteNoise F pos i.val).X t (u i)),neg_le_abs ((liteNoise F pos i.val).X t (z i))]
  have first:liteStart q 0=q:=by simp [liteStart]
  have C:=M (first.symm ▸ pos) (first.symm ▸ cap) Q S ne (first.symm ▸ range) k ck hk
    R.μ (fun _:Fin n=>F.μ) f law H c D hn d0 re v
  have eq:{w|f (w,v)∈({ω:Q.Ω|∀t∈S,Q.X t ω≤k t})}={w|∀t∈S,liteChainRead F pos n R v w t≤k t}:=by
    ext w;change (∀t∈S,Q.X t (T (v,w))≤k t) ↔ _
    simp only [get,liteChainRead,Set.mem_ofPred_eq]
  have pre:T ⁻¹' ({ω:Q.Ω|∀t∈S,Q.X t ω≤k t})={z|∀t∈S,liteChainRead F pos n R z.1 z.2 t≤k t}:=by
    ext z;change (∀t∈S,Q.X t (T z)≤k t) ↔ _
    simp only [get,liteChainRead,Set.mem_ofPred_eq]
  have prob:=congrArg ENNReal.toReal (MT.measure_preimage (light_window_below_meas Q S ne ck).nullMeasurableSet)
  rw [pre] at prob
  rw [eq] at C
  exact C.trans_eq (congrArg (fun x:ℝ=>(∏i,A*(1+(H i (v i)+D i))^K)*x) prob.symm)
#print axioms brownian_prefix_sections
end KiwiLean.R033
