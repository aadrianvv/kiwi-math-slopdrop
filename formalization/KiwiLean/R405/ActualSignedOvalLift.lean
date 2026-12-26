import KiwiLean.R405.ActualOvalPeriod

/-! # The lift of the genuine analytic advancement has signed unit degree
The original restriction to the oval is a homeomorphism. Its degree ±1 is
proved for its actual real lift and is then transported, by unique lifting,
to the complex advancement on the whole plane. -/
namespace KiwiLean.R405.ParabolicCertificate
open Set Filter Function Topology Complex
open scoped Manifold ContDiff ComplexConjugate
noncomputable section

theorem advance_signed_oval_lift {Y:Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [IsManifold 𝓘(ℂ) ω Y] {p:ℂ→Y} (hp:IsCoveringMap p) (chart:ProjectionChartReads p)
    {g:Y→Y} (hg:ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω g) {K:AddCircle (1:ℝ)→Y} (u:AddCircle (1:ℝ)≃ₜAddCircle 1)
    (act:∀s,g (K s)=K (u s)) {κ:ℝ→ℂ} (ck:Continuous κ) (pk:∀t:ℝ,p (κ t)=K t)
    {τ:ℂ} (ks:∀t,κ (t+1)=κ t+τ) (deckτ:∀z,p (z+τ)=p z) :
    ∃ (F:ℂ→ℂ) (σ:ℂ),Differentiable ℂ F ∧ (∀z,p (F z)=g (p z)) ∧ (σ=τ ∨ σ= -τ) ∧
        ∀z,F (z+τ)=F z+σ := by
  obtain ⟨b,hb⟩:=QuotientAddGroup.mk_surjective (u 0)
  obtain ⟨U,cU,U0,uU,sig⟩:=real_circle_homeomorph_lift u b hb
  let G:C(ℂ,Y):=⟨g∘p,hg.continuous.comp hp.continuous⟩
  have base:p (κ b)=G (κ 0):=by
    change p (κ b)=g (p (κ 0));rw [pk,pk,act,hb,AddCircle.coe_zero]
  obtain ⟨F,⟨f0,pr⟩,_⟩:=hp.existsUnique_continuousMap_lifts G (κ 0) (κ b) base
  have eq (z:ℂ):p (F z)=g (p z):=congrFun pr z
  have hol:ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (p∘F) := by
    change p ∘ (F:ℂ→ℂ)=g∘p at pr
    rw [pr];exact hg.comp (projection_genuinely_holomorphic chart)
  have fA:Differentiable ℂ F := fun z=>
    ((continuous_lift_is_holomorphic chart F.continuous hol) z).contDiffAt.analyticAt.differentiableAt
  have both:(F ∘ κ)=κ∘U:=hp.eq_of_comp_eq (F.continuous.comp ck) (ck.comp cU)
    (funext fun z=>by change p (F (κ z))=p (κ (U z));rw [eq,pk,pk,act,uU])
    0 (by change F (κ 0)=κ (U 0);rw [f0,U0])
  have T (s:ℝ): F (κ s)=κ (U s):=congrFun both s
  have scm (v:ℂ) (same:∀z,p (z+v)=p z) (v0:F (κ 0+τ)=F (κ 0)+v) :
      ∀z,F (z+τ)=F z+v := by
    let A:=fun z:ℂ=>F (z+τ)
    let B:=fun z:ℂ=>F z+v
    have H:A=B:=hp.eq_of_comp_eq (F.continuous.comp (continuous_id.add continuous_const))
      (F.continuous.add continuous_const) (funext fun z=>by
        change p (F (z+τ))=p (F z+v);rw [eq,same,eq,deckτ]) (κ 0) v0
    exact congrFun H
  rcases sig with plus|minus
  · refine ⟨F,τ,fA,eq,Or.inl rfl,scm τ deckτ ?_⟩
    rw [←ks 0,T,T,plus,ks]
  · have inv (z:ℂ):p (z+ -τ)=p z:=by
      have H:=deckτ (z+ -τ)
      simpa only [neg_add_cancel_right] using H.symm
    refine ⟨F,-τ,fA,eq,Or.inr rfl,scm (-τ) inv ?_⟩
    rw [←ks 0,T,T,minus]
    have t:=ks (U 0-1)
    rw [sub_add_cancel] at t
    linear_combination -t

#print axioms advance_signed_oval_lift
end
end KiwiLean.R405.ParabolicCertificate
