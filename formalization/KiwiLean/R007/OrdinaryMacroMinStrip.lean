import KiwiLean.R007.IndependentMacroReadout
/-! Anti-concentration of an entire finite family with a common Gaussian
direction. Arbitrarily many cut ranks cost exactly ONE Gaussian density,
because a minimum commutes with the common translation. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4a.Isonormal KiwiLean.R007.Switch.Low
open scoped ENNReal RealInnerProductSpace MeasureTheory ProbabilityTheory

theorem finite_min_translate {ι:Type*}(s:Finset ι)(non:s.Nonempty)(f:ι→ℝ)(c:ℝ):
    s.inf' non (fun i=>f i+c)=s.inf' non f+c:=by
  obtain ⟨i,im,e⟩:=s.exists_mem_eq_inf' non f
  apply le_antisymm
  · rw [e];exact Finset.inf'_le _ im
  · apply (Finset.le_inf'_iff non _).2
    intro i hi;exact add_le_add (Finset.inf'_le f hi) le_rfl

theorem finite_min_meas {ι E:Type*}[Countable ι][MeasurableSpace E]
    (s:Finset ι)(non:s.Nonempty)(f:ι→E→ℝ)(mf:∀i,Measurable (f i)):
    Measurable (fun z=>s.inf' non (fun i=>f i z)):=by
  apply measurable_of_Ioi
  intro t
  have eq:(fun z=>s.inf' non (fun i=>f i z)) ⁻¹' Ioi t=
      ⋂i,⋂(_hi:i∈s),{z:E|t<f i z}:=by ext z;simp only [Set.mem_preimage,Set.mem_Ioi,Finset.lt_inf'_iff,mem_iInter,mem_ofPred_eq]
  rw [eq];exact MeasurableSet.iInter (fun i=>MeasurableSet.iInter (fun _=>measurableSet_lt measurable_const (mf i)))

theorem true_marked_minimum_strip {Ω I E:Type}[MeasurableSpace Ω][MeasurableSpace E][Countable I]
    {P:Measure Ω}[IsProbabilityMeasure P](J:Driving→ₗᵢ[ℝ]Lp ℝ 2 P)
    (law:∀u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    (μ:Measure E)[IsFiniteMeasure μ](s:Finset I)(non:s.Nonempty)(g:I→Driving)(v:Driving)
    (vp:0<‖v‖)(same:∀i,⟪g i,v⟫=‖v‖^2)(f:I→E→ℝ)(meas:∀i,Measurable (f i)){δ:ℝ}(dp:0≤δ):
    (μ.prod P).real {z:E×Ω|abs (s.inf' non (fun i=>f i z.1+J (g i) z.2))≤δ}≤
       (2*δ/‖v‖)*μ.real univ:=by
  let u:=fun i=>g i-v
  let F:=fun z:E×(I→ℝ)=>s.inf' non (fun i=>f i z.1+z.2 i)
  have fM:Measurable F:=finite_min_meas s non _ (fun i=>
    ((meas i).comp measurable_fst).add ((measurable_pi_apply i).comp measurable_snd))
  have ortho:∀i,⟪u i,v⟫=(0:ℝ):=by intro i;change ⟪g i-v,v⟫=(0:ℝ);rw [inner_sub_left,same,real_inner_self_eq_norm_sq,sub_self]
  have eq:∀ᵐz ∂P,∀i,J (g i) z=J (u i) z+J v z:=by
    apply ae_all_iff.mpr;intro i
    have H:=Lp.coeFn_add (J (u i)) (J v)
    rwa [←J.map_add,show u i+v=g i from sub_add_cancel _ _] at H
  have word:{z:E×Ω|abs (s.inf' non (fun i=>f i z.1+J (g i) z.2))≤δ}=ᵐ[μ.prod P]
    {z:E×Ω|abs (F (z.1,sheetRead J u z.2)+J v z.2)≤δ}:=by
    filter_upwards [(Measure.quasiMeasurePreserving_snd (μ:=μ) (ν:=P)).ae eq] with z hz
    apply propext
    change |s.inf' non (fun i=>f i z.1+J (g i) z.2)|≤δ ↔ _
    have H:=finite_min_translate s non (fun i=>f i z.1+J (u i) z.2) (J v z.2)
    simp_rw [hz,←add_assoc]
    rw [H]
    rfl
  rw [measureReal_congr word]
  exact genuine_independent_macro_strip J law μ u v vp ortho F fM dp
#print axioms true_marked_minimum_strip
end KiwiLean.R007.Gaussian
