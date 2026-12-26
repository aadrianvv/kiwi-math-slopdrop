import KiwiLean.R405.EntireRealOval
import KiwiLean.R405.PrescribedCoverBiholomorph
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
/-! # Deck transformations of a genuine holomorphic plane covering are translations
No linear model for the deck action is postulated. Both directions of the
actual topological deck map lift an analytic map in unramified charts. -/
namespace KiwiLean.R405
open Set Filter Function Topology Polynomial Complex ParabolicCertificate
open scoped Manifold ContDiff ComplexConjugate Polynomial
noncomputable section

theorem affine_of_plane_biholomorph (e:ℂ≃ₜℂ)
    (F:Differentiable ℂ e) (G:Differentiable ℂ e.symm) :
    ∃a b:ℂ,∀z:ℂ,e z=a*z+b := by
  obtain ⟨P,hP⟩:=entire_polynomial_of_injective F e.injective
  obtain ⟨Q,hQ⟩:=entire_polynomial_of_injective G e.symm.injective
  have H:P.comp Q=X := Polynomial.funext fun z=>by
    rw [eval_comp,eval_X,←hQ z,←hP];exact e.apply_symm_apply z
  have hd:=congrArg natDegree H
  rw [natDegree_comp,natDegree_X] at hd
  have hp:P.natDegree=1:=Nat.eq_one_of_dvd_one ⟨Q.natDegree,hd.symm⟩
  obtain ⟨a,b,t⟩:=exists_eq_X_add_C_of_natDegree_le_one hp.le
  exact ⟨a,b,fun z=>by simpa [t] using hP z⟩

theorem actual_plane_decks_translate {Y:Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    {p:ℂ→Y} (hc:IsCoveringMap p) (chart:ProjectionChartReads p)
    (d:deck p) : ∃b:ℂ,∀z,(d:ℂ≃ₜℂ) z=z+b := by
  let e:ℂ≃ₜℂ:=d
  have h:p ∘ e=p:=d.2
  have hi:p ∘ e.symm=p:=funext fun z=>by
    change p (e.symm z)=p z
    have H:=congrFun h (e.symm z)
    change p (e (e.symm z))=p (e.symm z) at H
    simpa only [e.apply_symm_apply] using H.symm
  have pa:=projection_genuinely_holomorphic chart
  have F:=continuous_lift_is_holomorphic chart e.continuous (h.symm ▸ pa)
  have G:=continuous_lift_is_holomorphic chart e.symm.continuous (hi.symm ▸ pa)
  obtain ⟨a,b,eq⟩:=affine_of_plane_biholomorph e
    (fun z=>(F z).contDiffAt.analyticAt.differentiableAt)
    (fun z=>(G z).contDiffAt.analyticAt.differentiableAt)
  by_cases ha:a=1
  · exact ⟨b,fun z=>by simpa [ha] using eq z⟩
  · let z:=b/(1-a)
    have hz:e z=z:=by
      rw [eq];dsimp [z]
      field_simp [sub_ne_zero.mpr (Ne.symm ha)];ring
    exact ⟨0,fun w=>by simpa only [add_zero] using deck_fix_implies_id hc d z hz w⟩

#print axioms affine_of_plane_biholomorph
#print axioms actual_plane_decks_translate
end
end KiwiLean.R405
