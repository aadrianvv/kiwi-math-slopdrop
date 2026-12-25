import KiwiLean.R033.ClippedChainRead
import KiwiLean.R033.ClippedSelectionOps
import KiwiLean.R033.DyadPathCore
import KiwiLean.R033.WindowChainInput
import KiwiLean.R033.SectionInput
/-! The Gaussian section price charges only the chosen blocks, even when
their indices have holes. Unselected noises, both before and after each
selected block, are still integrated with their original probability law. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal

theorem clipped_sparse_brownian_section (F:FBM.{0} (1/2)) (chain:WindowChainInput)
    (truePrice:∃K A:ℝ,0≤K ∧ 0<A ∧ FamilySectionInput (1/2) K A):
    ∃K A:ℝ,0≤K ∧ 0<A ∧ ∀{Y:Type}[MeasurableSpace Y]{q b:ℝ}(pos:0<q)(bp:0<b),2*q≤b→∀(n:ℕ)
      (R:PathLaw (windowKernel (cutDyad q b n) b))(ν:Fin n→Measure Y)[∀i,IsProbabilityMeasure (ν i)]
      (U:Fin n→Y→F.Ω),(∀i,MeasurePreserving (U i) (ν i) F.μ)→
      ∀(S:Set ℝ),S.Nonempty→(∀x∈S,q≤exp x ∧ exp x≤b)→∀k:ℝ→ℝ,Continuous k→(∀x∈S,0≤k x)→
      ∀(p:Fin n→Prop)[DecidablePred p](D:{i//¬p i}→ℝ),(∀i,0≤D i)→∀v:{i//¬p i}→Y,
      let L:=(Measure.pi (fun i:Subtype p=>ν i.val)).prod R.μ
      let P:=(Measure.pi ν).prod R.μ
      (L.real {w|∀t∈S,clippedChainRead F pos bp n R (fun i=>U i (fillSelection p w.1 v i)) w.2 t≤k t})*
        ∏i,(ν i.val).real {y|liteWeightedHeight (q:=q) F i.val.val (U i.val y)≤D i} ≤
      (∏i,A*(1+(liteWeightedHeight (q:=q) F i.val.val (U i.val (v i))+D i))^K)*
        P.real {z|∀t∈S,clippedChainRead F pos bp n R (fun i=>U i (z.1 i)) z.2 t≤k t}:=by
  obtain ⟨K,A,k0,a0,M⟩:=truePrice
  refine ⟨K,A,k0,a0,?_⟩
  intro Y mY q b pos bp cap n R ν hν U hU S ne range k ck hk p dp D d0 v
  let L:=Measure.pi fun i:Subtype p=>ν i.val
  let V:=Measure.pi fun i:{j//¬p j}=>ν i.val
  obtain ⟨Q,T,mT,get⟩:=chain n (cutDyad q b) (clippedDyadWindow F pos bp) R
  let a:=fun (z:(Fin n→Y)×R.Ω)=>T (fun i=>U i (z.1 i),z.2)
  have lawA:MeasurePreserving a ((Measure.pi ν).prod R.μ) Q.μ:=mT.comp
     ((measurePreserving_pi ν (fun _:Fin n=>F.μ) hU).prod (MeasurePreserving.id R.μ))
  let f:=fun z:((Subtype p→Y)×R.Ω)×({i//¬p i}→Y)=>a (fillSelection p z.1.1 z.2,z.1.2)
  have law:MeasurePreserving f ((L.prod R.μ).prod V) Q.μ:=lawA.comp
    (((fillSelection_law p ν).prod (MeasurePreserving.id R.μ)).comp (middle_rewire L V R.μ))
  let H:=fun (i:{j//¬p j})(y:Y)=>liteWeightedHeight (q:=q) F i.val.val (U i.val y)
  let c:=fun i:{j//¬p j}=>log (liteStart q i.val.val)
  have h0(i:{j//¬p j})(y:Y):0≤H i y:=mul_nonneg (sqrt_nonneg _) (liteHeightNonneg _ _ _)
  have pert(w:(Subtype p→Y)×R.Ω)(z u:{i//¬p i}→Y)(t:ℝ)(_ht:t∈S):
      Q.X t (f (w,u))-Q.X t (f (w,z))≤(∑i,(H i (z i)+H i (u i))*exp (-(1/2:ℝ)*|t-c i|)):=by
    simp only [f,a,get,add_sub_add_right_eq_sub]
    exact clipped_selection_change F p pos bp U w.1 z u t
  have first:cutDyad q b 0=q:=cutDyad_zero (by linarith only [pos,cap])
  have C:=M (first.symm ▸ pos) (first.symm ▸ cap) Q S ne (first.symm ▸ range) k ck hk
    (L.prod R.μ) (fun i:{j//¬p j}=>ν i.val) f law H c D h0 d0 pert v
  have eq:{w|f (w,v)∈({ω:Q.Ω|∀t∈S,Q.X t ω≤k t})}={w|∀t∈S,clippedChainRead F pos bp n R (fun i=>U i (fillSelection p w.1 v i)) w.2 t≤k t}:=by
    ext w;change (∀t∈S,Q.X t (T _)≤k t) ↔ _;simp only [get,clippedChainRead,Set.mem_ofPred_eq]
  have pre:a ⁻¹' ({ω:Q.Ω|∀t∈S,Q.X t ω≤k t})={z|∀t∈S,clippedChainRead F pos bp n R (fun i=>U i (z.1 i)) z.2 t≤k t}:=by
    ext z;change (∀t∈S,Q.X t (T _)≤k t) ↔ _;simp only [get,clippedChainRead,Set.mem_ofPred_eq]
  have total:=congrArg ENNReal.toReal (lawA.measure_preimage (light_window_below_meas Q S ne ck).nullMeasurableSet)
  rw [pre] at total
  rw [eq] at C
  exact C.trans_eq (congrArg (fun y:ℝ=>(∏i,A*(1+(H i (v i)+D i))^K)*y) total.symm)
#print axioms clipped_sparse_brownian_section
end KiwiLean.R033
