import KiwiLean.R033.GroupVectors
import KiwiLean.R033.GroupMaxPrice
import KiwiLean.R033.CltInput
/-! Pairing whole rows independently preserves both full iid marginals.
This identifies the independent group boundary errors and every
within-row excursion in the every-prefix comparison on the same space. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset
open scoped ENNReal MeasureTheory ProbabilityTheory

variable {E Ω:Type*} [MeasurableSpace E] [MeasurableSpace Ω]
variable {P:Measure Ω} [IsProbabilityMeasure P] {rowLaw:Measure E}

def readRow {l:ℕ}(hl:0<l) (Y:ℕ→Ω→E)(U:E→Fin l→ℝ)(j:ℕ)(w:Ω):ℝ:=
  U (Y (j/l) w) ⟨j%l,Nat.mod_lt _ hl⟩
def rowTotal {l:ℕ}(U:E→Fin l→ℝ)(v:E):ℝ:=∑j:Fin l,U v j
def rowFourth {l:ℕ}(U:E→Fin l→ℝ)(v:E):ℝ:=(runAbs (zeroExtend (U v)) l)^4

omit [MeasurableSpace E] [MeasurableSpace Ω] in
theorem read_row_eq {l g j:ℕ}(hl:0<l)(hj:j<l)(Y:ℕ→Ω→E)(U:E→Fin l→ℝ)(w:Ω):
    readRow hl Y U (g*l+j) w=U (Y g w) ⟨j,hj⟩:=by
  have div:(g*l+j)/l=g:=by rw [Nat.add_comm,Nat.add_mul_div_right _ _ hl,Nat.div_eq_of_lt hj,zero_add]
  have mod:(g*l+j)%l=j:=by rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hj]
  unfold readRow; simp only [div];exact congrArg (U (Y g w)) (Fin.ext mod)

omit [MeasurableSpace E] [MeasurableSpace Ω] in
theorem read_row_sum {l:ℕ}(hl:0<l)(Y:ℕ→Ω→E)(U:E→Fin l→ℝ)(g:ℕ)(w:Ω):
    pref (groupPart (fun j=>readRow hl Y U j w) l g) l=rowTotal U (Y g w):=by
  rw [rowTotal,Finset.sum_fin_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j hj
  have lt:=mem_range.mp hj
  simpa only [dite_eq_left lt,groupPart] using read_row_eq hl lt Y U w

omit [MeasurableSpace E] [MeasurableSpace Ω] in
theorem read_row_fourth {l:ℕ}(hl:0<l)(Y:ℕ→Ω→E)(U:E→Fin l→ℝ)(g:ℕ)(w:Ω):
    (runAbs (groupPart (fun j=>readRow hl Y U j w) l g) l)^4=rowFourth U (Y g w):=by
  apply congrArg (fun z:ℝ=>z^4)
  apply runAbs_data
  intro j hj
  simpa only [groupPart,zeroExtend,dite_eq_left hj] using read_row_eq hl hj Y U w

theorem rowTotal_meas {l:ℕ}(U:E→Fin l→ℝ)(m:Measurable U):Measurable (rowTotal U):=
  Finset.measurable_fun_sum _ (fun j _=>(measurable_pi_apply j).comp m)
theorem rowFourth_meas {l:ℕ}(U:E→Fin l→ℝ)(m:Measurable U):Measurable (rowFourth U):=
  ((runAbs_meas _).comp (Measurable.of_eval (fun j=>(zeroExtend_meas j).comp m))).pow_const _
theorem rowTotal_L2 {l:ℕ}(U:E→Fin l→ℝ)(H:∀j,MemLp (fun v=>U v j) 2 rowLaw):
    MemLp (rowTotal U) 2 rowLaw:=by
  exact memLp_finsetSum (univ:Finset (Fin l)) (fun j _=>H j)

theorem pair_rows_prefix {l:ℕ}(hl:0<l)(m:ℕ)(Y:ℕ→Ω→E)(my:∀i,Measurable (Y i))
    (law:∀i,HasLaw (Y i) rowLaw P)(ind:iIndepFun Y P)
    (U V:E→Fin l→ℝ)(mu:Measurable U)(mv:Measurable V)
    (u2:∀j,MemLp (fun w=>U w j) 2 rowLaw)(v2:∀j,MemLp (fun w=>V w j) 2 rowLaw)
    (mean:(∫w,rowTotal U w-rowTotal V w ∂rowLaw)=0)
    (u4:Integrable (rowFourth U) rowLaw)(v4:Integrable (rowFourth V) rowLaw):
    (∫w,(runAbs (fun j=>readRow hl Y U j w-readRow hl Y V j w) (m*l))^2 ∂P)
     ≤3*(4*(m:ℝ)*(∫w,(rowTotal U w-rowTotal V w)^2 ∂rowLaw)+
       √(((m:ℝ)+1)*(∫w,rowFourth U w ∂rowLaw))+√(((m:ℝ)+1)*(∫w,rowFourth V w ∂rowLaw))) :=by
  let d:=fun w=>rowTotal U w-rowTotal V w
  have md:Measurable d:=(rowTotal_meas _ mu).sub (rowTotal_meas _ mv)
  have D:MemLp d 2 rowLaw:=(rowTotal_L2 U u2).sub (rowTotal_L2 V v2)
  let Z:=fun j=>d ∘ Y j
  have Zind:iIndepFun Z P:=ind.comp (fun _=>d) (fun _=>md)
  have Zm(j:ℕ):Measurable (Z j):=md.comp (my j)
  have Zlp(j:ℕ):MemLp (Z j) 2 P:=(law j).memLp_comp D
  have Z0(j:ℕ):P[Z j]=0:=((law j).integral_comp md.aestronglyMeasurable).trans mean
  have Zvar(j:ℕ):Var[Z j;P]=∫w,d w^2 ∂rowLaw:=by
    rw [variance_of_integral_eq_zero (Zm j).aemeasurable (Z0 j)]
    exact (law j).integral_comp (f:=fun v=>d v^2) (md.pow_const 2).aestronglyMeasurable
  have rank(F:E→Fin l→ℝ)(mF:Measurable F)(f4:Integrable (rowFourth F) rowLaw)(j:ℕ):
      Integrable (fun w=>(runAbs (groupPart (fun t=>readRow hl Y F t w) l j) l)^4) P ∧
      (∫w,(runAbs (groupPart (fun t=>readRow hl Y F t w) l j) l)^4 ∂P)=∫z,rowFourth F z ∂rowLaw:=by
    simp_rw [read_row_fourth]
    exact ⟨(law j).integrable_comp f4,(law j).integral_comp (rowFourth_meas _ mF).aestronglyMeasurable⟩
  have stitch:=stitched_L2 (readRow hl Y U) (readRow hl Y V)
    (fun j=>((measurable_pi_apply _).comp mu).comp (my _)) (fun j=>((measurable_pi_apply _).comp mv).comp (my _))
    (fun j=>(law _).memLp_comp (u2 (⟨j%l,Nat.mod_lt _ hl⟩:Fin l)))
    (fun j=>(law _).memLp_comp (v2 (⟨j%l,Nat.mod_lt _ hl⟩:Fin l))) hl m Z
    (fun i w=>by rw [groupDiff,read_row_sum,read_row_sum];rfl)
    Zind Zm Zlp Z0 (fun j=>(rank U mu u4 j).1) (fun j=>(rank V mv v4 j).1)
  simp_rw [Zvar,fun j=>(rank U mu u4 j).2,fun j=>(rank V mv v4 j).2] at stitch
  simpa only [sum_const,card_range,nsmul_eq_mul,Nat.cast_succ,d,mul_assoc] using stitch

omit [IsProbabilityMeasure P] in
theorem pair_rows_marginal {l:ℕ}(hl:0<l)(m:ℕ)(Y:ℕ→Ω→E)
    (law:∀i,HasLaw (Y i) rowLaw P)(ind:iIndepFun Y P)
    (U:E→Fin l→ℝ){ν:Measure ℝ}[IsProbabilityMeasure ν]
    (u:MeasurePreserving U rowLaw (Measure.pi (fun _:Fin l=>ν))):
    HasLaw (fun w:Ω=>fun j:Fin (m*l)=>readRow hl Y U j.val w) (Measure.pi (fun _:Fin (m*l)=>ν)) P:=by
  let rows:=fun w (i:Fin m)=>Y i.val w
  have aLaw:HasLaw rows (Measure.pi (fun _:Fin m=>rowLaw)) P:=
    (ind.precomp (g:=fun j:Fin m=>j.val) Fin.val_injective).hasLaw_pi (fun i=>law i.val)
  have b:=measurePreserving_pi (fun _:Fin m=>rowLaw) (fun _=>Measure.pi (fun _:Fin l=>ν)) (fun _=>u)
  exact ((grouped_iid_law (m:=m) (l:=l) ν).comp b).hasLaw.fun_comp aLaw
#print axioms pair_rows_prefix
#print axioms pair_rows_marginal
end KiwiLean.R033
