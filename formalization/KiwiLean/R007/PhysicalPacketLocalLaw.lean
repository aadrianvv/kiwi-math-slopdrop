import KiwiLean.R007.OrdinaryToRetainedLocalEvent
import KiwiLean.R007.PhysicalLogPacketIdentity
import KiwiLean.R007.LogDyadicCells
/-! Raw physical-space charges, including cell-quadrature errors, may be
priced against the actual window survival without any independence between
the cell marks and the wall. All mark/probe correlations are transported
together by the positive-half-line white-noise change of variables. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a.Isonormal KiwiLean.R007.BlockFourier
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

theorem physical_local_mark_price {Ω:Type}[MeasurableSpace Ω]{P:Measure Ω}[IsProbabilityMeasure P]
    {J:Driving→ₗᵢ[ℝ]Lp ℝ 2 P}(law:∀u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P):
    ∃C:ℝ,0≤C ∧ ∀{ι κ:Type}[Countable ι]{T:ℝ}(t k:ι→ℝ){L n:ℕ}(_lp:0<L)(_nl:n≤L)
    (_T₁:1≤T)(_finish:Real.log ((L:ℝ)+n)≤T)(_times:∀i,t i∈Icc 0 T)(_levels:∀i,0≤k i)
    (u:κ→ℝ→ℝ)(_mu:∀i,Measurable (u i))(hu:∀i,MemLp (u i) 2 volume)
    (_localized:∀i x,x∉Ioc (L:ℝ) ((L:ℝ)+n)→u i x=0)
    (S:Set (κ→ℝ)),MeasurableSet S→
    let A:={z|∀i,J (physicalLoad T (t i)) z≤k i}
    let F:={(z:Ω)|(fun i=>J ((hu i).toLp (u i)) z)∈S}
    (P.restrict A).real F≤P.real A*C*Real.sqrt (P.real F):=by
  obtain ⟨C,c0,S₀⟩:=retained_local_white_event law
  refine ⟨C,c0,?_⟩;intro ι κ _ T t k L n lp nl T₁ fin times levels u mu hu localized S ms A F
  let v:=fun i=>(positive_pull_mem (mu i) (hu i)).toLp (logPull (u i))
  have Lp:0<(L:ℝ):=by exact_mod_cast lp
  have en:0<(L:ℝ)+n:=by positivity
  have supp(i:κ):sheetSupported (Ioc (log L) (log ((L:ℝ)+n))) (v i):=by
    filter_upwards [(positive_pull_mem (mu i) (hu i)).coeFn_toLp] with s h
    intro outs
    rw [show v i s=logPull (u i) s from h,logPull]
    have outside:exp s∉Ioc (L:ℝ) ((L:ℝ)+n):=by
      rintro ⟨a,b⟩;exact outs ⟨(log_lt_iff_lt_exp Lp).mpr a,(le_log_iff_exp_le en).mpr b⟩
    rw [localized i _ outside,mul_zero]
  let w:PriceWindow ι κ:=
    {T:=T,a:=log L,b:=log ((L:ℝ)+n),t:=t,k:=k,u:=v,T_one:=T₁,
     a_nonneg:=(log_dyadic_window L n lp nl).1,ab:=(log_dyadic_window L n lp nl).2.1,
     bT:=fin,width:=(log_dyadic_window L n lp nl).2.2,times:=times,levels:=levels,support:=supp}
  let f:κ⊕ι→ℝ→ℝ:=Sum.elim u (fun i=>physicalFun T (t i))
  have mf:∀j,Measurable (f j):=by
    intro j;cases j with
    | inl i=>exact mu i
    | inr i=>exact stencil_meas T (.inr (t i))
  have hf:∀j,MemLp (f j) 2 volume:=by
    intro j;cases j with
    | inl i=>exact hu i
    | inr i=>exact physical_mem T (t i)
  have sup:∀j,∀x∉Ioi 0,f j x=0:=by
    intro j x out;cases j with
    | inl i=>exact localized i x (fun a=>out (Lp.trans a.1))
    | inr i=>exact positive_stencil_zero T (.inr (t i)) out
  let raw:=fun (z:Ω)(j:κ⊕ι)=>J (Sum.elim (fun i=>(hu i).toLp _) (fun i=>physicalLoad T (t i)) j) z
  let pulled:=fun (z:Ω)(j:κ⊕ι)=>J (Sum.elim v (fun i=>interior T (t i)) j) z
  have idis:IdentDistrib raw pulled P P:=by
    have H:=positive_packet_log_law law law f mf hf sup
    have r(j:κ⊕ι):(hf j).toLp (f j)=Sum.elim (fun i=>(hu i).toLp _) (fun i=>physicalLoad T (t i)) j:=by
      cases j <;> rfl
    have l(j:κ⊕ι):(positive_pull_mem (mf j) (hf j)).toLp _=Sum.elim v (fun i=>interior T (t i)) j:=by
      cases j with
      | inl i=>rfl
      | inr i=>exact (positive_stencil_identifies T (.inr (t i))).2
    simpa only [r,l,raw,pulled] using H
  let D: Set ((κ⊕ι)→ℝ):={x|(fun i=>x (.inl i))∈S}
  let E: Set ((κ⊕ι)→ℝ):={x|∀i,x (.inr i)≤k i}
  have md:MeasurableSet D:=(Measurable.of_eval (fun i:κ=>measurable_pi_apply (X:=fun _:κ⊕ι=>ℝ) (Sum.inl i))) ms
  have me:MeasurableSet E:=by simp only [E,ofPred_forall];exact MeasurableSet.iInter (fun i=>measurableSet_le (measurable_pi_apply _) measurable_const)
  have Dm:=congrArg ENNReal.toReal (idis.measure_mem_eq md)
  have Em:=congrArg ENNReal.toReal (idis.measure_mem_eq me)
  have Im:=congrArg ENNReal.toReal (idis.measure_mem_eq (md.inter me))
  let F':={(z:Ω)|(fun i=>J (v i) z)∈S}
  have mF:MeasurableSet F:=(Measurable.of_eval (fun i=>eval_meas J _)) ms
  have mF':MeasurableSet F':=(Measurable.of_eval (fun i=>eval_meas J _)) ms
  change P.real F=P.real F' at Dm
  change P.real A=P.real (w.accept J) at Em
  change P.real (F∩A)=P.real (F'∩w.accept J) at Im
  have price:=S₀ w S ms
  change (P.restrict (w.accept J)).real F'≤_ at price
  rw [measureReal_restrict_apply mF',←Dm,←Em,←Im] at price
  rwa [measureReal_restrict_apply mF]
#print axioms physical_local_mark_price
end KiwiLean.R007.Gaussian
