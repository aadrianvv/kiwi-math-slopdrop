import KiwiLean.R400.FixedCuspAnchor
import KiwiLean.R400.ThetaLambdaCovering

/-!
# Compactly based holomorphic theta lifts for the actual winding anchor

A single compact set of upper-plane base values works for every
punctured-plane map whose chosen base value is in the checked
noncusp anchor. The normalization uses only the already checked
compact modular deck representatives and actual holomorphic covering.
-/

namespace KiwiLean.R400.FixedCompactBasedLift

open Complex Set Filter UpperHalfPlane
open scoped Topology
open FixedCuspAnchor ThetaLambdaCovering LambdaCompactReduction ThetaLambdaLaw

noncomputable section

def targetAnchor : Set PuncturedPlane :=
  (Subtype.val : PuncturedPlane→ℂ) ⁻¹' anchorCompact

theorem targetAnchor_compact : IsCompact targetAnchor := by
  let _ : CompactSpace anchorCompact := isCompact_iff_compactSpace.mp anchorCompact_isCompact
  let e : anchorCompact→PuncturedPlane := fun z => ⟨z,anchorCompact_avoids z.2⟩
  have eC : Continuous e := continuous_subtype_val.subtype_mk _
  have eq : targetAnchor=range e := by
    ext w
    constructor
    · intro hw
      exact ⟨⟨w,hw⟩,Subtype.ext rfl⟩
    · rintro ⟨w,rfl⟩
      exact w.2
  rw [eq]
  exact isCompact_range eC

/-- One compact upper half-plane set serves arbitrary convex domains and
every admissible choice of moving basepoint. -/
theorem exists_compact_based_analytic_theta_lifts :
    ∃ K : Set ℍ, IsCompact K ∧ ∀ {U : Set ℂ} {f : ℂ→ℂ} {z₀ : ℂ},
      IsOpen U → Convex ℝ U → z₀∈U →
      AnalyticOnNhd ℂ f U → (∀ z∈U, f z≠0 ∧ f z≠1) → f z₀∈anchorCompact →
      ∃ (τ : ℂ→ℂ) (p : ℍ), p∈K ∧ (p:ℂ)=τ z₀ ∧
        AnalyticOnNhd ℂ τ U ∧ (∀ z∈U, 0<(τ z).im) ∧
        EqOn (thetaLambda ∘ τ) f U := by
  classical
  obtain ⟨K,kc,normalize⟩ := has_compact_deck_representatives targetAnchor targetAnchor_compact
  refine ⟨K,kc,?_⟩
  intro U f z₀ op convex base analytic avoids anchor
  let zBase : U := ⟨z₀,base⟩
  let _ : ContractibleSpace U := convex.contractibleSpace ⟨z₀,base⟩
  let _ : LocallyPathConnectedSpace U := op.isOpenEmbedding_subtypeVal.locallyPathConnectedSpace
  let F : C(U,PuncturedPlane) :=
    ⟨fun u => ⟨f u,avoids u u.2⟩,((continuousOn_iff_continuous_domRestrict.mp
      analytic.continuousOn)).subtype_mk _⟩
  obtain ⟨q,qAbove⟩ := lambdaMap_surjective (F zBase)
  obtain ⟨h,hDeck,hBase⟩ := normalize q (by rw [qAbove]; exact anchor)
  have liftsBase : lambdaMap (h q)=F zBase := (hDeck q).trans qAbove
  obtain ⟨L,⟨start,projects⟩,_⟩ := existsUnique_lambda_lift F zBase (h q) liftsBase
  let τ : ℂ→ℂ := fun z => if hz : z∈U then (L ⟨z,hz⟩:ℂ) else 0
  have value (z : ℂ) (hz : z∈U) : τ z=(L ⟨z,hz⟩:ℂ) := by simp [τ,hz]
  have τCont : ContinuousOn τ U := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact (UpperHalfPlane.continuous_coe.comp L.continuous).congr fun z => (value _ z.2).symm
  have τUpper (z : ℂ) (hz : z∈U) : 0<(τ z).im := by
    rw [value z hz]
    exact (L ⟨z,hz⟩).im_pos
  have projection : EqOn (thetaLambda ∘ τ) f U := by
    intro z hz
    change thetaLambda (τ z)=f z
    rw [value z hz]
    exact congrArg Subtype.val (congrFun projects ⟨z,hz⟩)
  refine ⟨τ,h q,hBase,?_,?_,τUpper,projection⟩
  · rw [value z₀ base]
    exact congrArg (fun u : ℍ => (u:ℂ)) start.symm
  · intro z hz
    apply analyticAt_of_continuous_lambda_lift (τUpper z hz)
      (τCont.continuousAt (op.mem_nhds hz)) (analytic z hz)
    filter_upwards [op.mem_nhds hz] with u hu
    exact projection hu

end
end KiwiLean.R400.FixedCompactBasedLift
