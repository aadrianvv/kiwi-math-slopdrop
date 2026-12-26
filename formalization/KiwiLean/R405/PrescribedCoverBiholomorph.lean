import KiwiLean.R405.ParabolicSurfaceLifts
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
/-! # Every chosen lift of an actual automorphism is itself biholomorphic
This applies to the near-identity family, so identifying deck maps as Möbius
transformations does not quietly assume that the normalized lifts are Möbius.
The exact local chart hypotheses are those proved for the genuine analytic
universal path-cover projection: it reads as the identity in maximal atlases.
-/
namespace KiwiLean.R405
open Set Filter Function Topology
open scoped Manifold ContDiff
noncomputable section

/-- Turn a *prescribed* continuous lift, not a possibly unrelated chosen one,
into a homeomorphism by lifting the inverse at the matching point. -/
theorem prescribed_cover_lift_homeomorph {E X:Type*} [TopologicalSpace E] [TopologicalSpace X]
    [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] (p:E→X) (hp:IsCoveringMap p)
    (f:X≃ₜX) (F:C(E,E)) (h:∀z,p (F z)=f (p z)) (o:E) :
    ∃ B:E≃ₜE,(∀z,B z=F z) ∧ ∀z,p (B.symm z)=f.symm (p z) := by
  let G:C(E,X):=⟨f.symm ∘ p,f.symm.continuous.comp hp.continuous⟩
  have start:p o=G (F o) := by change _=f.symm (p (F o));rw [h,f.symm_apply_apply]
  obtain ⟨H,⟨h0,w⟩,_⟩:=hp.existsUnique_continuousMap_lifts G (F o) o start
  have hu (z:E):p (H z)=f.symm (p z) := congrFun w z
  have inv₁:((H:E→E) ∘ (F:E→E))=id := hp.eq_of_comp_eq (H.continuous.comp F.continuous) continuous_id
    (funext fun z => by change p (H (F z))=p z;rw [hu,h,f.symm_apply_apply]) o h0
  have inv₂:((F:E→E) ∘ (H:E→E))=id := hp.eq_of_comp_eq (F.continuous.comp H.continuous) continuous_id
    (funext fun z => by change p (F (H z))=p z;rw [h,hu,f.apply_symm_apply]) (F o)
    (show F (H (F o))=F o by rw [h0])
  let B:E≃ₜ E := {
    toFun:=F
    invFun:=H
    left_inv:=congrFun inv₁
    right_inv:=congrFun inv₂
    continuous_toFun:=F.continuous
    continuous_invFun:=H.continuous }
  exact ⟨B,fun _=>rfl,hu⟩

variable {E X A:Type*} [TopologicalSpace E] [ChartedSpace ℂ E] [IsManifold 𝓘(ℂ) ω E]
  [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]

/-- Literally the local conclusion of the genuine path cover theorem
`exists_charts_pathCoverProj_comm`; neither p nor lifts are assumed analytic. -/
def ProjectionChartReads (p:E→X) : Prop := ∀u:E,
    ∃e∈IsManifold.maximalAtlas 𝓘(ℂ) ω E,∃d∈IsManifold.maximalAtlas 𝓘(ℂ) ω X,
      u∈e.source ∧ p u∈d.source ∧ MapsTo p e.source d.source ∧ ∀v∈e.source,d (p v)=e v

omit [IsManifold 𝓘(ℂ) ω E] [IsManifold 𝓘(ℂ) ω X] in
theorem projection_genuinely_holomorphic {p:E→X} (hr:ProjectionChartReads p) :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω p := by
  intro u
  obtain ⟨e,he,d,hd,hu,hv,mp,r⟩:=hr u
  have ea:=contMDiffAt_of_mem_maximalAtlas (I:=𝓘(ℂ)) (n:=ω) he hu
  have da:=contMDiffAt_symm_of_mem_maximalAtlas (I:=𝓘(ℂ)) (n:=ω) hd (d.map_source hv)
  rw [r u hu] at da
  apply (da.comp u ea).congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds hu] with w hw
  change p w=d.symm (e w)
  rw [←r w hw,d.left_inv (mp hw)]

omit [IsManifold 𝓘(ℂ) ω E] [IsManifold 𝓘(ℂ) ω X] in
theorem continuous_lift_is_holomorphic [TopologicalSpace A] [ChartedSpace ℂ A]
    {p:E→X} (hr:ProjectionChartReads p) {F:A→E} (hc:Continuous F)
    (h:ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (p ∘ F)) : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω F := by
  intro x
  obtain ⟨e,he,d,hd,hu,hv,_,r⟩:=hr (F x)
  have ea:=contMDiffAt_symm_of_mem_maximalAtlas (I:=𝓘(ℂ)) (n:=ω) he (e.map_source hu)
  have da:=contMDiffAt_of_mem_maximalAtlas (I:=𝓘(ℂ)) (n:=ω) hd hv
  have dd:=da.comp x (h x)
  rw [←r (F x) hu] at ea
  apply (ea.comp x dd).congr_of_eventuallyEq
  filter_upwards [hc.continuousAt.eventually (e.open_source.mem_nhds hu)] with w hw
  change F w=e.symm (d (p (F w)))
  rw [r (F w) hw,e.left_inv hw]

omit [IsManifold 𝓘(ℂ) ω E] [IsManifold 𝓘(ℂ) ω X] in
theorem prescribed_cover_lift_biholomorphic [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
    (p:E→X) (hp:IsCoveringMap p) (chart:ProjectionChartReads p)
    (f:X ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ X) (F:C(E,E)) (eq:∀z,p (F z)=f (p z)) (o:E) :
    ∃ B:E ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ E,∀z,B z=F z := by
  obtain ⟨B,hB,inv⟩:=prescribed_cover_lift_homeomorph p hp f.toHomeomorph F eq o
  have pA:=projection_genuinely_holomorphic chart
  have fA:ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (p ∘ B) := by
    have H:(p ∘ B)=f ∘ p := funext fun z => (congrArg p (hB z)).trans (eq z)
    rw [H];exact f.contMDiff.comp pA
  have iA:ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (p ∘ B.symm) := by
    have H:(p ∘ B.symm)=f.symm ∘ p := funext inv
    rw [H];exact f.symm.contMDiff.comp pA
  exact ⟨{ B.toEquiv with
    contMDiff_toFun:=continuous_lift_is_holomorphic chart B.continuous fA
    contMDiff_invFun:=continuous_lift_is_holomorphic chart B.symm.continuous iA },hB⟩

#print axioms prescribed_cover_lift_homeomorph
#print axioms prescribed_cover_lift_biholomorphic
end
end KiwiLean.R405
