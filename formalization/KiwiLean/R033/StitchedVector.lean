import KiwiLean.R033.PairedRowPrice
import KiwiLean.R033.RestoreFinite
/-! Genuine finite coupling of *raw* iid increments with the Gaussian
increments, controlling the maximum over every prefix. The block-total
couplings are copied independently; within each copied row and between
the two coupled marginals no further independence is asserted. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset
open scoped ENNReal MeasureTheory
def PairPaths (n:ℕ):= (Fin n→ℝ)×(Fin n→ℝ)
instance pairPathsMeas (n:ℕ):MeasurableSpace (PairPaths n):=inferInstanceAs (MeasurableSpace ((Fin n→ℝ)×(Fin n→ℝ)))
def pathLoss {n:ℕ}(z:PairPaths n):ℝ:=finiteGap z.1 z.2
theorem pathLoss_meas (n:ℕ):Measurable (@pathLoss n):=by
  let d:=fun (z:PairPaths n)(k:Fin n)=>z.1 k-z.2 k
  have md:Measurable d:=Measurable.of_eval (fun k=>((measurable_pi_apply k).comp measurable_fst).sub ((measurable_pi_apply k).comp measurable_snd))
  exact ((runAbs_meas n).comp (Measurable.of_eval (fun j=>(zeroExtend_meas j).comp md))).pow_const _
theorem stitched_vector_coupling {E:Type} [MeasurableSpace E] (Q:Measure E)[IsProbabilityMeasure Q]
    (ν ρ:Measure ℝ)[IsProbabilityMeasure ν][IsProbabilityMeasure ρ]
    {l:ℕ}(hl:0<l)(m:ℕ)(U V:E→Fin l→ℝ)
    (u:MeasurePreserving U Q (Measure.pi (fun _:Fin l=>ν)))(v:MeasurePreserving V Q (Measure.pi (fun _:Fin l=>ρ)))
    (Z:ℝ→ℝ)(mz:Measurable Z)(u2:MemLp (fun x:ℝ=>x) 2 ν)(z4:MemLp Z 4 ν)(v4:MemLp (fun x:ℝ=>x) 4 ρ)
    (mu0:(∫x,x ∂ν)=0)(mz0:(∫x,Z x ∂ν)=0)(mv0:(∫x,x ∂ρ)=0)
    (mz2:(∫x,Z x^2 ∂ν)=1)(mv2:(∫x,x^2 ∂ρ)=1):
    ∃σ:Measure (PairPaths (m*l)),IsProbabilityMeasure σ ∧
       MeasurePreserving Prod.fst σ (Measure.pi (fun _:Fin (m*l)=>ν)) ∧
       MeasurePreserving Prod.snd σ (Measure.pi (fun _:Fin (m*l)=>ρ)) ∧
       (∫z,pathLoss z ∂σ) ≤ 8*(m:ℝ)*(l:ℝ)*(∫x,(x-Z x)^2 ∂ν)+
         6*(4*(m:ℝ)*(l:ℝ)*(∫v,(groupStatistic l (markedRow U Z v)-groupStatistic l (V v))^2 ∂Q)+
           √(((m:ℝ)+1)*(16*((l:ℝ)*(∫x,Z x^4 ∂ν)+3*(l:ℝ)^2)))+
           √(((m:ℝ)+1)*(16*((l:ℝ)*(∫x,x^4 ∂ρ)+3*(l:ℝ)^2)))):=by
  obtain ⟨Ω,mΩ,P,Y,my,yLaw,ind,p⟩:=exists_iid ℕ Q
  let _:=mΩ
  let _:=p
  let X:=fun (w:Ω)(j:Fin (m*l))=>readRow hl Y U j.val w
  let N:=fun (w:Ω)(j:Fin (m*l))=>readRow hl Y V j.val w
  have xm:Measurable X:=Measurable.of_eval (fun j=>((measurable_pi_apply _).comp u.measurable).comp (my _))
  have nm:Measurable N:=Measurable.of_eval (fun j=>((measurable_pi_apply _).comp v.measurable).comp (my _))
  have xp:MeasurePreserving X P (Measure.pi (fun _:Fin (m*l)=>ν)):=⟨xm,(pair_rows_marginal hl m Y yLaw ind U u).map_eq⟩
  have np:MeasurePreserving N P (Measure.pi (fun _:Fin (m*l)=>ρ)):=⟨nm,(pair_rows_marginal hl m Y yLaw ind V v).map_eq⟩
  let pair:=fun w:Ω=>(X w,N w)
  let σ:Measure (PairPaths (m*l)):=P.map pair
  have pm:Measurable pair:=xm.prodMk nm
  let _ : IsProbabilityMeasure σ:=(Measure.isProbabilityMeasure_map_iff pm.aemeasurable).mpr inferInstance
  have xσ:MeasurePreserving Prod.fst σ (Measure.pi (fun _:Fin (m*l)=>ν)):=by
    refine ⟨measurable_fst,?_⟩
    change (P.map pair).map Prod.fst=_
    rw [Measure.map_map measurable_fst pm];exact xp.map_eq
  have nσ:MeasurePreserving Prod.snd σ (Measure.pi (fun _:Fin (m*l)=>ρ)):=by
    refine ⟨measurable_snd,?_⟩
    change (P.map pair).map Prod.snd=_
    rw [Measure.map_map measurable_snd pm];exact np.map_eq
  refine ⟨σ,inferInstance,xσ,nσ,?_⟩
  have C:=actual_clipped_prefix hl m Y my yLaw ind U V u v Z mz z4 v4 mz0 mv0 mz2 mv2
  have v2:MemLp (fun x:ℝ=>x) 2 ρ:=v4.mono_exponent (by norm_num)
  have D:=restore_finite_raw ν X N xp nm u2 mu0
      (fun j=>v2.comp_measurePreserving ((measurePreserving_eval _ j).comp np)) Z mz (z4.mono_exponent (by norm_num)) mz0
  have eq(w:Ω):finiteGap (fun j=>Z (X w j)) (N w)=(runAbs (fun j=>Z (readRow hl Y U j w)-readRow hl Y V j w) (m*l))^2:=by
    apply congrArg (fun t:ℝ=>t^2)
    apply runAbs_congr_upto
    intro j hj;simp only [zeroExtend,dite_eq_left hj];rfl
  simp_rw [eq] at D
  change (∫z,pathLoss z ∂P.map pair)≤_
  rw [integral_map pm.aemeasurable (pathLoss_meas _).aestronglyMeasurable]
  change (∫w,finiteGap (X w) (N w) ∂P)≤_
  push_cast at D
  linarith only [C,D]
#print axioms stitched_vector_coupling
end KiwiLean.R033
