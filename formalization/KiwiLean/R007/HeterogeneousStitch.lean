import KiwiLean.R033.PairedRows
/-! An R007 adapter of Kiwi's R033 `pair_rows_prefix`. The two
observable maps may be held fixed on a common paired-row space,
but the entire joint coupling law, including all cell marginals,
is free to vary from row to row. Consequently the original
Durfee-side geometric variance profile need not be frozen. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.R033
open scoped ENNReal MeasureTheory ProbabilityTheory
variable {E Ω:Type*} [MeasurableSpace E] [MeasurableSpace Ω]
variable {P:Measure Ω} [IsProbabilityMeasure P]
theorem varying_rows_prefix (L:ℕ→Measure E) [∀i,IsProbabilityMeasure (L i)] {l:ℕ}(hl:0<l)(m:ℕ)(Y:ℕ→Ω→E)(my:∀i,Measurable (Y i))
    (law:∀i,HasLaw (Y i) (L i) P)(ind:iIndepFun Y P)
    (U V:E→Fin l→ℝ)(mu:Measurable U)(mv:Measurable V)
    (u2:∀i j,MemLp (fun w=>U w j) 2 (L i))(v2:∀i j,MemLp (fun w=>V w j) 2 (L i))
    (mean:∀i,(∫w,rowTotal U w-rowTotal V w ∂L i)=0)
    (u4:∀i,Integrable (rowFourth U) (L i))(v4:∀i,Integrable (rowFourth V) (L i)):
    (∫w,(runAbs (fun j=>readRow hl Y U j w-readRow hl Y V j w) (m*l))^2 ∂P)
     ≤3*(4*(∑i∈range m,∫w,(rowTotal U w-rowTotal V w)^2 ∂L i)+
       √(∑i∈range (m+1),∫w,rowFourth U w ∂L i)+√(∑i∈range (m+1),∫w,rowFourth V w ∂L i)) :=by
  let d:=fun w=>rowTotal U w-rowTotal V w
  have md:Measurable d:=(rowTotal_meas _ mu).sub (rowTotal_meas _ mv)
  have D(j:ℕ):MemLp d 2 (L j):=(rowTotal_L2 U (u2 j)).sub (rowTotal_L2 V (v2 j))
  let Z:=fun j=>d ∘ Y j
  have Zind:iIndepFun Z P:=ind.comp (fun _=>d) (fun _=>md)
  have Zm(j:ℕ):Measurable (Z j):=md.comp (my j)
  have Zlp(j:ℕ):MemLp (Z j) 2 P:=(law j).memLp_comp (D j)
  have Z0(j:ℕ):P[Z j]=0:=((law j).integral_comp md.aestronglyMeasurable).trans (mean j)
  have Zvar(j:ℕ):Var[Z j;P]=∫w,d w^2 ∂L j:=by
    rw [variance_of_integral_eq_zero (Zm j).aemeasurable (Z0 j)]
    exact (law j).integral_comp (f:=fun v=>d v^2) (md.pow_const 2).aestronglyMeasurable
  have rank(F:E→Fin l→ℝ)(mF:Measurable F)(f4:∀i,Integrable (rowFourth F) (L i))(j:ℕ):
      Integrable (fun w=>(runAbs (groupPart (fun t=>readRow hl Y F t w) l j) l)^4) P ∧
      (∫w,(runAbs (groupPart (fun t=>readRow hl Y F t w) l j) l)^4 ∂P)=∫z,rowFourth F z ∂L j:=by
    simp_rw [read_row_fourth]
    exact ⟨(law j).integrable_comp (f4 j),(law j).integral_comp (rowFourth_meas _ mF).aestronglyMeasurable⟩
  have stitch:=stitched_L2 (readRow hl Y U) (readRow hl Y V)
    (fun j=>((measurable_pi_apply _).comp mu).comp (my _)) (fun j=>((measurable_pi_apply _).comp mv).comp (my _))
    (fun j=>(law _).memLp_comp (u2 _ (⟨j%l,Nat.mod_lt _ hl⟩:Fin l)))
    (fun j=>(law _).memLp_comp (v2 _ (⟨j%l,Nat.mod_lt _ hl⟩:Fin l))) hl m Z
    (fun i w=>by rw [groupDiff,read_row_sum,read_row_sum];rfl)
    Zind Zm Zlp Z0 (fun j=>(rank U mu u4 j).1) (fun j=>(rank V mv v4 j).1)
  simp_rw [Zvar,fun j=>(rank U mu u4 j).2,fun j=>(rank V mv v4 j).2] at stitch
  exact stitch

#print axioms varying_rows_prefix
end KiwiLean.R007.BlockFourier
