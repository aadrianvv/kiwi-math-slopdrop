import KiwiLean.R033.PairedRows
import KiwiLean.R033.GroupResidualMax
/-! Full finite-row output of an independent product of genuine vector
couplings. If one centers and variance-normalizes each clipped letter,
the original fourth moments control *all* intermediate partial sums. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset
open scoped ENNReal MeasureTheory ProbabilityTheory

variable {E Ω:Type} [MeasurableSpace E] [MeasurableSpace Ω]
variable {P:Measure Ω} [IsProbabilityMeasure P] {Q:Measure E}
variable {ν:Measure ℝ} [IsProbabilityMeasure ν]
def markedRow {l:ℕ}(U:E→Fin l→ℝ)(Z:ℝ→ℝ)(v:E):Fin l→ℝ:=fun j=>Z (U v j)
theorem markedRow_meas {l:ℕ}{U:E→Fin l→ℝ}{Z:ℝ→ℝ}(mU:Measurable U)(mZ:Measurable Z):
    Measurable (markedRow U Z):=Measurable.of_eval (fun j=>mZ.comp ((measurable_pi_apply j).comp mU))

theorem genuine_row_fourth {l:ℕ}(U:E→Fin l→ℝ)
    (u:MeasurePreserving U Q (Measure.pi (fun _:Fin l=>ν)))(Z:ℝ→ℝ)
    (mz:Measurable Z)(L:MemLp Z 4 ν)(mean:(∫x,Z x ∂ν)=0)(sq:(∫x,Z x^2 ∂ν)=1):
    Integrable (rowFourth (markedRow U Z)) Q ∧
       (∫v,rowFourth (markedRow U Z) v ∂Q)≤16*((l:ℝ)*(∫x,Z x^4 ∂ν)+3*(l:ℝ)^2):=by
  let f:=rowFourth (markedRow (fun x:Fin l→ℝ=>x) Z)
  have m:Measurable f:=rowFourth_meas _ (markedRow_meas measurable_id mz)
  have A:=finite_group_max_fourth ν l Z mz L mean sq
  refine ⟨u.hasLaw.integrable_comp (f:=f) A.1,?_⟩
  exact (u.hasLaw.integral_comp (f:=f) m.aestronglyMeasurable).le.trans A.2

theorem genuine_row_total {l:ℕ}(U:E→Fin l→ℝ)
    (u:MeasurePreserving U Q (Measure.pi (fun _:Fin l=>ν)))(Z:ℝ→ℝ)
    (mz:Measurable Z)(L:MemLp Z 2 ν)(mean:(∫x,Z x ∂ν)=0):
    Integrable (rowTotal (markedRow U Z)) Q ∧ (∫v,rowTotal (markedRow U Z) v ∂Q)=0:=by
  let F:=fun (j:Fin l) (v:E)=>Z (U v j)
  have p(j:Fin l):MeasurePreserving (fun v=>U v j) Q ν:=(measurePreserving_eval _ j).comp u
  have int(j:Fin l):Integrable (F j) Q:=(p j).hasLaw.integrable_comp (L.integrable (by norm_num))
  have eq(j:Fin l):(∫v,F j v ∂Q)=0:=((p j).hasLaw.integral_comp mz.aestronglyMeasurable).trans mean
  refine ⟨integrable_finsetSum _ (fun j _=>int j),?_⟩
  change (∫v,∑j:Fin l,F j v ∂Q)=0
  rw [integral_finsetSum _ (fun j _=>int j)]
  simp only [eq,sum_const_zero]

theorem genuine_row_risk {l:ℕ}(hl:0<l)(U V:E→Fin l→ℝ):
    (∫v,(rowTotal U v-rowTotal V v)^2 ∂Q)=
     (l:ℝ)*(∫v,(groupStatistic l (U v)-groupStatistic l (V v))^2 ∂Q):=by
  have lp:0<(l:ℝ):=by exact_mod_cast hl
  have E(v:E):(rowTotal U v-rowTotal V v)^2=(l:ℝ)*(groupStatistic l (U v)-groupStatistic l (V v))^2:=by
    simp only [rowTotal,groupStatistic,←sub_div,div_pow,sq_sqrt lp.le]
    field_simp [lp.ne']
  simp_rw [E];rw [integral_const_mul]

theorem actual_clipped_prefix {l:ℕ}(hl:0<l)(m:ℕ)(Y:ℕ→Ω→E)(my:∀i,Measurable (Y i))
    (law:∀i,HasLaw (Y i) Q P)(ind:iIndepFun Y P)
    {ρ:Measure ℝ} [IsProbabilityMeasure ρ]
    (U V:E→Fin l→ℝ)(u:MeasurePreserving U Q (Measure.pi (fun _:Fin l=>ν)))
    (v:MeasurePreserving V Q (Measure.pi (fun _:Fin l=>ρ)))
    (Z:ℝ→ℝ)(mz:Measurable Z)(z4:MemLp Z 4 ν)(v4:MemLp (fun x:ℝ=>x) 4 ρ)
    (mz0:(∫x,Z x ∂ν)=0)(mv0:(∫x,x ∂ρ)=0)(mz2:(∫x,Z x^2 ∂ν)=1)(mv2:(∫x,x^2 ∂ρ)=1):
    (∫w,(runAbs (fun j=>Z (readRow hl Y U j w)-readRow hl Y V j w) (m*l))^2 ∂P)
    ≤3*(4*(m:ℝ)*(l:ℝ)*(∫v,(groupStatistic l (markedRow U Z v)-groupStatistic l (V v))^2 ∂Q)+
        √(((m:ℝ)+1)*(16*((l:ℝ)*(∫x,Z x^4 ∂ν)+3*(l:ℝ)^2)))+
        √(((m:ℝ)+1)*(16*((l:ℝ)*(∫x,x^4 ∂ρ)+3*(l:ℝ)^2)))):=by
  let W:=markedRow U Z
  have lp:MemLp Z 2 ν:=z4.mono_exponent (by norm_num)
  have rp:MemLp (fun x:ℝ=>x) 2 ρ:=v4.mono_exponent (by norm_num)
  obtain ⟨wu,eu⟩:=genuine_row_total U u Z mz lp mz0
  obtain ⟨wv,ev⟩:=genuine_row_total V v (fun x:ℝ=>x) measurable_id rp mv0
  change Integrable (rowTotal W) Q at wu
  change (∫t,rowTotal W t ∂Q)=0 at eu
  change Integrable (rowTotal V) Q at wv
  change (∫t,rowTotal V t ∂Q)=0 at ev
  have e:(∫t,rowTotal W t-rowTotal V t ∂Q)=0:=by rw [integral_sub wu wv,eu,ev,sub_self]
  obtain ⟨iu,pu⟩:=genuine_row_fourth U u Z mz z4 mz0 mz2
  obtain ⟨iv,pv⟩:=genuine_row_fourth V v (fun x:ℝ=>x) measurable_id v4 mv0 mv2
  have S:=pair_rows_prefix hl m Y my law ind W V (markedRow_meas u.measurable mz) v.measurable
    (fun j=>lp.comp_measurePreserving ((measurePreserving_eval _ j).comp u))
    (fun j=>rp.comp_measurePreserving ((measurePreserving_eval _ j).comp v)) e iu iv
  rw [genuine_row_risk hl W V] at S
  rw [←mul_assoc (4*(m:ℝ)) (l:ℝ)] at S
  apply S.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact add_le_add (add_le_add le_rfl (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left pu (by positivity))))
       (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left pv (by positivity)))
#print axioms genuine_row_fourth
#print axioms actual_clipped_prefix
end KiwiLean.R033
