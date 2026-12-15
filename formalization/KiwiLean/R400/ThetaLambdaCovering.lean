module

public import KiwiLean.R400.LambdaCompactReduction
public import KiwiLean.R400.CoveringFromCompactDeck
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Topology.Homotopy.Lifting

@[expose] public section

/-!
# The actual theta ratio is a holomorphic covering

The holomorphic inverse theorem applies at every point of the upper
half-plane. Compact representatives modulo genuine modular deck
transformations promote these local inverses to evenly covered
neighborhoods. In particular one can lift the manuscript's simply
connected w-strip without an assumed uniformization map.
-/

namespace KiwiLean.R400.ThetaLambdaCovering

open Set Filter Function UpperHalfPlane
open JacobiProduct StripAmplitude GoldbergThetaDuplication ModularLogDerivative
open ThetaLambdaLaw LambdaFiniteSymmetries LambdaCompactReduction CoveringFromCompactDeck
open scoped Topology
noncomputable section

theorem thetaLambda_analyticAt {τ : ℂ} (inside : τ ∈ upper) :
    AnalyticAt ℂ thetaLambda τ := by
  have diff : DifferentiableOn ℂ thetaLambda upper :=
    fun z hz => (thetaLambdaData.derivative z hz).differentiableAt.differentiableWithinAt
  exact diff.analyticAt (isOpen_upper.mem_nhds inside)

theorem thetaLambda_deriv_ne_zero {τ : ℂ} (inside : τ ∈ upper) : deriv thetaLambda τ ≠ 0 := by
  have avoids := thetaLambdaData.avoids τ inside
  have three := (actualDuplicationData.nonzero τ inside).1
  rw [(thetaLambdaData.derivative τ inside).deriv]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    (pow_ne_zero 4 three)) avoids.1) (sub_ne_zero.mpr (Ne.symm avoids.2))

theorem punctured_open : IsOpen {z : ℂ | z ≠ 0 ∧ z ≠ 1} :=
  (isOpen_ne_fun continuous_id (continuous_const (y := (0 : ℂ)))).inter
    (isOpen_ne_fun continuous_id (continuous_const (y := (1 : ℂ))))

theorem punctured_pathConnected : IsPathConnected {z : ℂ | z ≠ 0 ∧ z ≠ 1} := by
  have h : {z : ℂ | z ≠ 0 ∧ z ≠ 1} = ({(0 : ℂ), 1} : Set ℂ)ᶜ := by ext z; simp
  rw [h]
  exact Set.Countable.isPathConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; norm_num) (by simp)

private local instance : LocallyCompactSpace PuncturedPlane :=
  punctured_open.isOpenEmbedding_subtypeVal.locallyCompactSpace

private local instance : LocallyPathConnectedSpace PuncturedPlane :=
  punctured_open.isOpenEmbedding_subtypeVal.locallyPathConnectedSpace

private local instance : PathConnectedSpace PuncturedPlane :=
  isPathConnected_iff_pathConnectedSpace.mp punctured_pathConnected

theorem lambdaMap_isLocalHomeomorph : IsLocalHomeomorph lambdaMap := by
  have hθ : IsLocalHomeomorphOn thetaLambda upper := by
    intro τ hτ
    let h := (thetaLambda_analyticAt hτ).hasStrictDerivAt.hasStrictFDerivAt_equiv
      (thetaLambda_deriv_ne_zero hτ)
    exact ⟨h.toOpenPartialHomeomorph thetaLambda, h.mem_toOpenPartialHomeomorph_source, rfl⟩
  have hcoe : IsLocalHomeomorphOn ((↑) : ℍ → ℂ) univ :=
    UpperHalfPlane.isOpenEmbedding_coe.isLocalHomeomorph.isLocalHomeomorphOn
  have localBig : IsLocalHomeomorph (thetaLambda ∘ ((↑) : ℍ → ℂ)) :=
    isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr (hθ.comp hcoe fun τ _ => τ.im_pos)
  have cont : Continuous lambdaMap := localBig.continuous.subtype_mk _
  exact IsLocalHomeomorph.of_comp (f := lambdaMap) (g := (Subtype.val : PuncturedPlane → ℂ))
    localBig punctured_open.isOpenEmbedding_subtypeVal.isLocalHomeomorph cont

theorem lambdaMap_isCoveringMap : IsCoveringMap lambdaMap :=
  isCoveringMap_of_compact_deck_representatives lambdaMap_isLocalHomeomorph
    has_compact_deck_representatives

theorem lambdaMap_surjective : Surjective lambdaMap := by
  intro x
  let e : ℍ := ⟨Complex.I, by simp⟩
  let γ : Path (lambdaMap e) x := PathConnectedSpace.somePath _ _
  let lifted := lambdaMap_isCoveringMap.liftPath γ e γ.source
  have comp := lambdaMap_isCoveringMap.liftPath_lifts γ e γ.source
  exact ⟨lifted 1, (congrFun comp 1).trans γ.target⟩

/-- Based lifts for the actual classical theta ratio, not a
hypothetical covering supplied as an extra input. -/
theorem existsUnique_lambda_lift {A : Type*} [TopologicalSpace A]
    [SimplyConnectedSpace A] [LocallyPathConnectedSpace A]
    (f : C(A, PuncturedPlane)) (a₀ : A) (τ₀ : ℍ) (atBase : lambdaMap τ₀ = f a₀) :
    ∃! F : C(A, ℍ), F a₀ = τ₀ ∧ lambdaMap ∘ F = f :=
  lambdaMap_isCoveringMap.existsUnique_continuousMap_lifts f a₀ τ₀ atBase

/-- A continuous local lift of a holomorphic map is itself
holomorphic: compose with the actual analytic local inverse. -/
theorem analyticAt_of_continuous_lambda_lift {f F : ℂ → ℂ} {z : ℂ}
    (atUpper : F z ∈ upper) (hF : ContinuousAt F z) (hf : AnalyticAt ℂ f z)
    (lift : thetaLambda ∘ F =ᶠ[𝓝 z] f) : AnalyticAt ℂ F z := by
  let hLambda := thetaLambda_analyticAt atUpper
  let nLambda := thetaLambda_deriv_ne_zero atUpper
  let inv := hLambda.hasStrictDerivAt.localInverse _ _ _ nLambda
  have inverseAnalytic : AnalyticAt ℂ inv (thetaLambda (F z)) :=
    hLambda.analyticAt_localInverse nLambda
  have atPoint : thetaLambda (F z) = f z := lift.eq_of_nhds
  have inverseAnalytic' : AnalyticAt ℂ inv (f z) := atPoint ▸ inverseAnalytic
  have af : AnalyticAt ℂ (inv ∘ f) z := inverseAnalytic'.comp hf
  have nearbyInv : (fun τ => inv (thetaLambda τ)) =ᶠ[𝓝 (F z)] id :=
    HasStrictDerivAt.eventually_left_inverse ..
  apply af.congr
  filter_upwards [lift, hF.eventually nearbyInv] with w wLift wInv
  change thetaLambda (F w) = f w at wLift
  change inv (f w) = F w
  rw [← wLift]
  exact wInv

/-- Checking the deck endpoint at a single basepoint suffices; the
entire translation identity follows by uniqueness, not by a new
monodromy assumption at every source point. -/
theorem lift_equivariance_of_endpoint {A : Type*} [TopologicalSpace A] [PreconnectedSpace A]
    {f : A → PuncturedPlane} {F : A → ℍ} {shift : A → A} {deck : ℍ → ℍ}
    (hF : Continuous F) (hshift : Continuous shift) (hdeck : Continuous deck)
    (lift : lambdaMap ∘ F = f) (period : f ∘ shift = f)
    (fixed : lambdaMap ∘ deck = lambdaMap)
    (a : A) (endpoint : F (shift a) = deck (F a)) :
    F ∘ shift = deck ∘ F := by
  apply lambdaMap_isCoveringMap.eq_of_comp_eq (hF.comp hshift) (hdeck.comp hF) _ a endpoint
  rw [← Function.comp_assoc, lift, period, ← Function.comp_assoc, fixed, lift]

end
end KiwiLean.R400.ThetaLambdaCovering
