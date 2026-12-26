import KiwiLean.R405.ActualPlaneReflection

/-! # The entire real oval supplies its own nonzero deck translation
All fibers of this unramified plane cover are given by genuine translations.
The real parametrization, the affine real structure and its nonzero period
are obtained together. In particular this is not a reduction that assumes
the universal lift of the oval already winds around a cylinder. -/
namespace KiwiLean.R405.ParabolicCertificate
open Set Filter Function Topology Complex
open scoped Manifold ContDiff ComplexConjugate
noncomputable section

theorem plane_cover_periods {Y:Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    {p:ℂ→Y} (hp:IsCoveringMap p) (chart:ProjectionChartReads p)
    {x y:ℂ} (eq:p x=p y) : ∀u:ℂ,p (u+(y-x))=p u := by
  obtain ⟨d,h⟩:=universal_deck_transitive hp eq
  obtain ⟨b,hb⟩:=actual_plane_decks_translate hp chart d
  have B:b=y-x:=by have H: x+b=y := (hb x).symm.trans h;linear_combination H
  intro u
  rw [←B,←hb]
  exact congrFun d.2 u

theorem actual_plane_oval_period {Y:Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    {p:ℂ→Y} (hp:IsCoveringMap p) (ps:Surjective p) (chart:ProjectionChartReads p)
    (j:Y→Y) (cj:Continuous j) (ji:Involutive j) (ja:OriginalAntiholomorphic j)
    (K:AddCircle (1:ℝ)→Y) (cK:Continuous K) (iK:Injective K) (fix:∀x,j (K x)=K x) :
    ∃ (κ:ℝ→ℂ) (a b τ:ℂ),Continuous κ ∧ (∀t:ℝ,p (κ t)=K t) ∧
      (∀t,a*conj (κ t)+b=κ t) ∧ τ≠0 ∧ (∀t,κ (t+1)=κ t+τ) ∧ ∀z,p (z+τ)=p z := by
  obtain ⟨o,ho⟩:=ps (K 0)
  let Q:C(ℝ,Y):=⟨K ∘ ((↑):ℝ→AddCircle (1:ℝ)),cK.comp continuous_quotient_mk'⟩
  have h0:p o=Q 0:=by simpa [Q] using ho
  obtain ⟨κ,⟨k0,pk⟩,_⟩:=hp.existsUnique_continuousMap_lifts Q 0 o h0
  have k (t:ℝ):p (κ t)=K t:=congrFun pk t
  have Jfix:j (p o)=p o:=by rw [ho,fix]
  obtain ⟨J,a,b,cJ,_,Jo,Jp,Jform⟩:=actual_plane_real_affine_lift hp chart cj ji ja o Jfix
  have fix' (t:ℝ):a*conj (κ t)+b=κ t:=by
    rw [←Jform]
    apply collection_fixed_on_lift hp cJ Jp κ κ.continuous (0:ℝ) (by rwa [k0])
    intro u;rw [k,fix]
  have proj:p ∘ κ=p ∘ (fun t:ℝ=>κ (t+1)):=by
    funext t;change p (κ t)=p (κ (t+1))
    rw [k,k,AddCircle.coe_add_period]
  obtain ⟨d,hd⟩:=lift_comparison_by_deck hp (0:ℝ) κ.continuous
    (κ.continuous.comp (continuous_id.add continuous_const)) proj
  obtain ⟨τ,hτ⟩:=actual_plane_decks_translate hp chart d
  have shift (t:ℝ):κ (t+1)=κ t+τ:=(hd t).symm.trans (hτ (κ t))
  exact ⟨κ,a,b,τ,κ.continuous,k,fix',real_lift_monodromy_ne p K iK κ κ.continuous k fix' shift,shift,
    fun z=>by rw [←hτ];exact congrFun d.2 z⟩

#print axioms plane_cover_periods
#print axioms actual_plane_oval_period
end
end KiwiLean.R405.ParabolicCertificate
