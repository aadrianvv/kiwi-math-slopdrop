module

public import KiwiLean.R400.LambdaWordMonodromy

@[expose] public section

/-!
# Transport a marked loop from λ(i)=1/2 to an arbitrary basepoint

An arbitrary image loop need not start at 1/2. Lift a specified
change-of-basepoint path from i. The lifted conjugate loop has
the checked matrix endpoint at i; traversing the connector again
from that endpoint is the deck translate of the original connector.
Cancelling the reflected connector transports the same matrix to the
actual starting value. No normalization of the input loop is assumed.
-/

namespace KiwiLean.R400.LambdaMarkedTransport

open Set Function unitInterval UpperHalfPlane
open scoped Topology MatrixGroups
open LambdaFiniteSymmetries LambdaCompactReduction ThetaLambdaCovering
open LambdaMarkedLoops LambdaWordMonodromy
noncomputable section

theorem wordSL_smul_continuous (w : Word) : Continuous (fun τ : ℍ => wordSL w • τ) := by
  change Continuous (fun τ : ℍ => (Matrix.SpecialLinearGroup.mapGL ℝ (wordSL w)) • τ)
  exact continuous_const_smul _

/-- Actual lift of a connector from the canonical point. -/
def basedConnector {x : PuncturedPlane} (β : Path baseTarget x) :
    lambdaMap ⁻¹' {x} :=
  lambdaMap_isCoveringMap.monodromy (.mk β) ⟨baseTau, rfl⟩

theorem monodromy_word_deck {x y : PuncturedPlane} (β : Path x y)
    (τ : lambdaMap ⁻¹' {x}) (w : Word) :
    (lambdaMap_isCoveringMap.monodromy (.mk β)
      (⟨wordSL w • (τ : ℍ), (lambda_wordSL w τ).trans τ.2⟩ : lambdaMap ⁻¹' {x}) : ℍ) =
      wordSL w • (lambdaMap_isCoveringMap.monodromy (.mk β) τ : ℍ) := by
  let Γ := lambdaMap_isCoveringMap.liftPath β τ (β.source.trans τ.2.symm)
  let Γ' : C(I, ℍ) := ⟨fun u => wordSL w • Γ u, (wordSL_smul_continuous w).comp Γ.continuous⟩
  have projects : lambdaMap ∘ Γ' = β := by
    funext u
    exact (lambda_wordSL w (Γ u)).trans (congrFun
      (lambdaMap_isCoveringMap.liftPath_lifts β τ (β.source.trans τ.2.symm)) u)
  have start : Γ' 0 = wordSL w • (τ : ℍ) := by
    change wordSL w • Γ 0 = _
    rw [lambdaMap_isCoveringMap.liftPath_zero]
  exact lambdaMap_isCoveringMap.monodromy_eq_apply_one projects start

/-- If one connector makes the actual loop represent the marked
word, its actual lift at that connector's endpoint has the stated
deck matrix. -/
theorem transported_marked_endpoint {x : PuncturedPlane}
    (β : Path baseTarget x) (γ : Path x x) (y : ℝ) (hy : 1 ≤ y) (w : Word)
    (marking : ((β.trans γ).trans β.symm).Homotopic (wordLoop y hy w)) :
    lambdaMap_isCoveringMap.liftPath γ (basedConnector β)
      (γ.source.trans (basedConnector β).2.symm) 1 = wordSL w • (basedConnector β : ℍ) := by
  let cov := lambdaMap_isCoveringMap
  let A : Path.Homotopic.Quotient baseTarget x := .mk β
  let B : Path.Homotopic.Quotient x x := .mk γ
  let e : lambdaMap ⁻¹' {baseTarget} := ⟨baseTau, rfl⟩
  let ex : lambdaMap ⁻¹' {x} := basedConnector β
  let ey : lambdaMap ⁻¹' {x} := cov.monodromy B ex
  let e' : lambdaMap ⁻¹' {baseTarget} := ⟨wordSL w • baseTau, lambda_wordSL w baseTau⟩
  have closed : cov.monodromy ((A.trans B).trans A.symm) e = e' := by
    apply Subtype.ext
    change (cov.monodromy ((A.trans B).trans A.symm) e : ℍ) = wordSL w • baseTau
    rw [show A.symm = .mk β.symm from (Path.Homotopic.Quotient.mk_symm β).symm]
    rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_trans, cov.coe_monodromy_mk]
    exact lift_endpoint_of_marked_word y hy w _ marking
  have back : cov.monodromy A.symm ey = e' := by
    rw [cov.monodromy_trans_apply, cov.monodromy_trans_apply] at closed
    exact closed
  have forward : cov.monodromy A e' = ey := by
    rw [← back, ← cov.monodromy_trans_apply, Path.Homotopic.Quotient.symm_trans, cov.monodromy_refl]
    rfl
  change (ey : ℍ) = _
  rw [← forward]
  exact monodromy_word_deck β e w

end
end KiwiLean.R400.LambdaMarkedTransport
