import KiwiLean.R033.ClippedPairedDensity
/-! Genuine single-site conditional first moment, including when a clipped
last block is the selected site. The common mark can observe *both* sign noises
and the raw vector. No lower bound on the rare-event probability is used. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal

theorem clipped_single_mark_price {Y:Type}[MeasurableSpace Y]
    (F:FBM.{0} (1/2))(chain:WindowChainInput)(W:ℝ→F.Ω→ℝ)
    (wm:∀q,0<q→Measurable (W q))(wn:∀q,0<q→∀z,0≤W q z)(dom:ClippedOneDom F W)
    {q b:ℝ}(pos:0<q)(bp:0<b)(wide:2*q≤b)(n:ℕ)(R:PathLaw (windowKernel (cutDyad q b n) b))
    (p:Fin n→Prop)[DecidablePred p](j:{i//¬p i})(alone:∀i:{k//¬p k},i=j)
    (S:Set ℝ)(ne:S.Nonempty)(range:∀x∈S,q≤exp x ∧ exp x≤b)
    (k h:ℝ→ℝ)(ck:Continuous k)(ch:Continuous h)(hk:∀x∈S,0≤k x)(hh:∀x∈S,0≤h x)
    (ν:Measure Y)[IsProbabilityMeasure ν](u:Y→F.Ω×F.Ω)(U:MeasurePreserving u ν (F.μ.prod F.μ))
    (e:Y→ℝ)(e₀:∀y,0≤e y)(e₂:MemLp e 2 ν)
    (I:MemLp (W (liteStart q j.val.val)) 2 F.μ):
    let V:=Measure.pi fun _:{i//¬p i}=>ν
    let L:=(Measure.pi (fun _:Subtype p=>F.μ)).prod R.μ
    let C:=doubleSection (pairedReads (fun _:{i//¬p i}=>u))
      (selectedKacWindow F pos bp n R p S k) (selectedKacWindow F pos bp n R p S h)
    ((∫z in C,e (z.1 j) ∂V.prod (L.prod L))/(V.prod (L.prod L)).real C)^2≤
      (∫y,e y^2 ∂ν)*(∫w,W (liteStart q j.val.val) w^2 ∂F.μ)^2:=by
  let V:=Measure.pi fun _:{i//¬p i}=>ν
  let α:=Measure.pi fun _:{i//¬p i}=>F.μ
  let L:=(Measure.pi (fun _:Subtype p=>F.μ)).prod R.μ
  let A:=selectedKacWindow F pos bp n R p S k
  let B:=selectedKacWindow F pos bp n R p S h
  let U':=pairedReads (fun _:{i//¬p i}=>u)
  let C:=doubleSection U' A B
  let a:=liteStart q j.val.val
  let g:= fun z:({i//¬p i}→F.Ω)=>W a (z j)
  have ap:0<a:=litePos pos _
  have mg:Measurable g:=(wm _ ap).comp (measurable_pi_apply j)
  have evα:MeasurePreserving (fun z:({i//¬p i}→F.Ω)=>z j) α F.μ:=measurePreserving_eval _ _
  have evV:MeasurePreserving (fun z:({i//¬p i}→Y)=>z j) V ν:=measurePreserving_eval _ _
  have w₂:MemLp g 2 α:=I.comp_measurePreserving evα
  have eg: (∫z,g z^2 ∂α)=∫x,W a x^2 ∂F.μ:=evα.hasLaw.integral_comp ((wm _ ap).pow_const 2).aestronglyMeasurable
  have ee:(∫z,e (z j)^2 ∂V)=∫x,e x^2 ∂ν:=evV.hasLaw.integral_comp (e₂.aestronglyMeasurable.pow 2)
  have qlaw:MeasurePreserving U' V (α.prod α):=pairedReads_law (fun _=>ν) (fun _=>F.μ) _ (fun _=>U)
  have aM:MeasurableSet A:=(selectedKacWindow_law F chain pos bp n R p S ne k ck).1
  have bM:MeasurableSet B:=(selectedKacWindow_law F chain pos bp n R p S ne h ch).1
  have d(k':ℝ→ℝ)(ck':Continuous k')(hk':∀x∈S,0≤k' x)(v:({i//¬p i}→F.Ω)):
      let E:=selectedKacWindow F pos bp n R p S k'
      L.real (Prod.mk v ⁻¹' E)≤(α.prod L).real E*g v:=by
    have H:=dom pos bp wide n R p S ne range k' ck' hk' v
    have K:(∏i:{i//¬p i},W (liteStart q i.val.val) (v i))=g v:=
      Finset.prod_eq_single j (fun i _ ne'=>(ne' (alone i)).elim) (fun h'=>(h' (Finset.mem_univ _)).elim)
    dsimp only at H
    rw [K] at H
    exact H
  change ((∫z in C,e (z.1 j) ∂V.prod (L.prod L))/(V.prod (L.prod L)).real C)^2≤_
  by_cases hp:(V.prod (L.prod L)).real C=0
  · rw [hp,div_zero,zero_pow (by decide : 2≠0)]
    exact mul_nonneg (integral_nonneg (fun _=>sq_nonneg _)) (sq_nonneg _)
  have both:=doubleSection_mass L L qlaw aM bM
  have pp:0<(α.prod L).real A*(α.prod L).real B:=by
    rw [←both];exact lt_of_le_of_ne measureReal_nonneg (Ne.symm hp)
  have pa:0<(α.prod L).real A:=pos_of_mul_pos_left pp measureReal_nonneg
  have pb:0<(α.prod L).real B:=pos_of_mul_pos_right pp measureReal_nonneg
  have H:=two_channel_marked_price L L qlaw aM bM pa pb g g mg mg (fun z=>wn _ ap (z j)) w₂ w₂
    (d k ck hk) (d h ch hh) (fun z=>e (z j)) (fun z=>e₀ (z j)) (e₂.comp_measurePreserving evV)
  exact H.trans_eq (by rw [ee,eg,pow_two])
#print axioms clipped_single_mark_price
end KiwiLean.R033
