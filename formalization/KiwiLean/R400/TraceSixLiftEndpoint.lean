import KiwiLean.R400.LambdaMarkedTransport
import KiwiLean.R400.WordFreeMarkingTransport

/-!
# Recover a free marking from the endpoint on a specified λ sheet

One can read the endpoint of a freely marked loop on a suitable sheet.
Conversely, an endpoint equation on any one sheet determines the free
marking. The converse uses the simply connected *actual* upper half-plane:
project a connector to that sheet, then identify the two based lifts
of the conjugated loop and the canonical marked word.
-/

namespace KiwiLean.R400.TraceSixLiftEndpoint

open Set Function unitInterval UpperHalfPlane
open scoped MatrixGroups
open LambdaCompactReduction ThetaLambdaCovering LambdaMarkedLoops
open LambdaWordMonodromy LambdaMarkedTransport

noncomputable section

abbrev Fibre (x : PuncturedPlane) := lambdaMap ⁻¹' {x}

/-- Endpoint of the actual lifted path. -/
def endpoint {x y : PuncturedPlane} (p : Path x y) (τ : Fibre x) : Fibre y :=
  lambdaMap_isCoveringMap.monodromy (.mk p) τ

theorem endpoint_trans {x y z : PuncturedPlane} (p : Path x y) (q : Path y z) (τ : Fibre x) :
    endpoint (p.trans q) τ = endpoint q (endpoint p τ) := by
  unfold endpoint
  rw [Path.Homotopic.Quotient.mk_trans, IsCoveringMap.monodromy_trans_apply]

theorem endpoint_symm {x y : PuncturedPlane} (p : Path x y) (τ : Fibre x) :
    endpoint p.symm (endpoint p τ) = τ := by
  rw [← endpoint_trans]
  unfold endpoint
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_symm, IsCoveringMap.monodromy_refl]
  rfl

theorem endpoint_word_translate {x y : PuncturedPlane} (p : Path x y)
    (τ υ : Fibre x) (w : Word) (same : (υ : ℍ) = wordSL w • (τ : ℍ)) :
    (endpoint p υ : ℍ) = wordSL w • (endpoint p τ : ℍ) := by
  have eq : υ = (⟨wordSL w • (τ : ℍ), (lambda_wordSL w τ).trans τ.2⟩ : Fibre x) :=
    Subtype.ext same
  rw [eq]
  exact monodromy_word_deck p τ w

theorem exists_sheet_of_free_marking {x : PuncturedPlane} {p : Path x x}
    {y : ℝ} {hy : 1 ≤ y} {w : Word}
    (H : ClosedLoopHomotopy (wordLoop y hy w) p) :
    ∃ τ : Fibre x, (endpoint p τ : ℍ) = wordSL w • (τ : ℍ) := by
  obtain ⟨β, mark⟩ := FreeLoopMarking.exists_connector_of_free_loop_homotopy
    _ _ H.toContinuousMap H.apply_zero H.apply_one H.prop
  exact ⟨basedConnector β, transported_marked_endpoint β p y hy w mark⟩

private def start : Fibre baseTarget := ⟨baseTau, rfl⟩

private theorem based_of_endpoint (p : Path baseTarget baseTarget)
    (y : ℝ) (hy : 1 ≤ y) (w : Word)
    (reaches : (endpoint p start : ℍ) = wordSL w • baseTau) :
    p.Homotopic (wordLoop y hy w) := by
  let cov := lambdaMap_isCoveringMap
  let Γ := cov.liftPath p baseTau p.source
  have lifts := cov.liftPath_lifts p baseTau p.source
  let actual : Path baseTau (wordSL w • baseTau) :=
    ⟨Γ, cov.liftPath_zero p baseTau p.source, reaches⟩
  have H : actual.Homotopic (wordLift y hy w) := SimplyConnectedSpace.paths_homotopic _ _
  let proj : C(ℍ, PuncturedPlane) := ⟨lambdaMap, cov.continuous⟩
  have fin : baseTarget = proj (wordSL w • baseTau) := (lambda_wordSL w baseTau).symm
  have projected := (H.map proj).pathCast (rfl : baseTarget = proj baseTau) fin
  have left : ((actual.map proj.continuous).cast rfl fin : Path baseTarget baseTarget) = p := by
    apply Path.ext
    exact lifts
  have right : (((wordLift y hy w).map proj.continuous).cast rfl fin :
      Path baseTarget baseTarget) = wordLoop y hy w := by
    apply Path.ext
    exact funext (wordLift_projects y hy w)
  rwa [left, right] at projected

/-- No connector is an input: project a path on ℍ to the prescribed
initial sheet and cancel its return by actual monodromy. -/
theorem free_marking_of_endpoint {x : PuncturedPlane} (p : Path x x)
    (y : ℝ) (hy : 1 ≤ y) (w : Word) (τ : Fibre x)
    (reaches : (endpoint p τ : ℍ) = wordSL w • (τ : ℍ)) :
    Nonempty (ClosedLoopHomotopy (wordLoop y hy w) p) := by
  let β₀ : Path baseTau (τ : ℍ) := PathConnectedSpace.somePath _ _
  let β : Path baseTarget x := (β₀.map lambdaMap_isCoveringMap.continuous).cast rfl τ.2.symm
  have there : endpoint β start = τ := by
    apply Subtype.ext
    have lifts : lambdaMap ∘ β₀.toContinuousMap = β := rfl
    exact (lambdaMap_isCoveringMap.monodromy_eq_apply_one
      (γ := β) (e := start) (Γ := β₀.toContinuousMap) lifts β₀.source).trans β₀.target
  have back : endpoint β.symm τ = start := by rw [← there, endpoint_symm]
  have based : ((β.trans p).trans β.symm).Homotopic (wordLoop y hy w) := by
    apply based_of_endpoint
    rw [endpoint_trans, endpoint_trans, there,
      endpoint_word_translate β.symm τ (endpoint p τ) w reaches, back]
    rfl
  have undo : (β.symm.trans (β.trans p)).Homotopic p :=
    (Path.Homotopic.trans_assoc _ _ _).symm.trans
      (((Path.Homotopic.symm_trans β).hcomp (Path.Homotopic.refl p)).trans
        (Path.Homotopic.refl_trans p))
  exact ⟨(Path.Homotopy.toClosedLoopHomotopy based.symm.some).trans
    ((closedLoopTransSwap (β.trans p) β.symm).trans
      (Path.Homotopy.toClosedLoopHomotopy undo.some))⟩

end
end KiwiLean.R400.TraceSixLiftEndpoint
