import KiwiLean.R400.LambdaFibres
import KiwiLean.R400.WordFreeMarkingTransport

/-!
# R400: obtain an actual marked word of an arbitrary punctured-plane loop

Lift a based loop to the contractible upper half-plane. The proved
fibre description identifies its endpoint as the actual action of a
marked word. Contractibility identifies the two based lifts, so their
projections genuinely have the same path homotopy class. A connecting
path and a free cyclic interchange remove the chosen basing.
-/

set_option autoImplicit false

namespace KiwiLean.R400.LambdaWordExistence

open Set Function unitInterval UpperHalfPlane
open LambdaCompactReduction ThetaLambdaCovering LambdaFibres
open LambdaMarkedLoops LambdaWordMonodromy
noncomputable section

/-- Any loop based at the exact marking basepoint 1/2 is based-homotopic
to an actual finite word in the two marked loops and their inverses. -/
theorem based_punctured_loop_has_marked_word (γ : Path baseTarget baseTarget)
    (y : ℝ) (hy : 1 ≤ y) :
    ∃ word : Word, γ.Homotopic (wordLoop y hy word) := by
  let cov := lambdaMap_isCoveringMap
  let Γ := cov.liftPath γ baseTau γ.source
  have lifts := cov.liftPath_lifts γ baseTau γ.source
  have ends : lambdaMap (Γ 1) = baseTarget := (congrFun lifts 1).trans γ.target
  obtain ⟨word, wordEnd⟩ :=
    (lambdaMap_eq_iff_marked_word_action baseTau (Γ 1)).mp ends.symm
  let actualLift : Path baseTau (wordSL word • baseTau) :=
    ⟨Γ, cov.liftPath_zero γ baseTau γ.source, wordEnd.symm⟩
  have liftHomotopy : actualLift.Homotopic (wordLift y hy word) :=
    SimplyConnectedSpace.paths_homotopic _ _
  let p : C(ℍ, PuncturedPlane) := ⟨lambdaMap, lambdaMap_isLocalHomeomorph.continuous⟩
  have targetCast : baseTarget = p (wordSL word • baseTau) := (lambda_wordSL word baseTau).symm
  have projected := (liftHomotopy.map p).pathCast (rfl : baseTarget = p baseTau) targetCast
  have left : ((actualLift.map p.continuous).cast rfl targetCast :
      Path baseTarget baseTarget) = γ := by
    ext u
    exact congrArg Subtype.val (congrFun lifts u)
  have right : (((wordLift y hy word).map p.continuous).cast rfl targetCast :
      Path baseTarget baseTarget) = wordLoop y hy word := by
    ext u
    exact congrArg Subtype.val (wordLift_projects y hy word u)
  exact ⟨word, by simpa only [left, right] using projected⟩

/-- Free marking of any genuine punctured-plane loop, without assuming
it is already based at the canonical target. No count or cyclic
reduction condition is asserted about this first representative. -/
theorem punctured_loop_has_free_marked_word {x : PuncturedPlane} (γ : Path x x)
    (y : ℝ) (hy : 1 ≤ y) :
    ∃ word : Word, Nonempty (ClosedLoopHomotopy (wordLoop y hy word) γ) := by
  let _ : PathConnectedSpace PuncturedPlane := isPathConnected_iff_pathConnectedSpace.mp punctured_pathConnected
  let β : Path baseTarget x := PathConnectedSpace.somePath _ _
  let based := (β.trans γ).trans β.symm
  obtain ⟨word, homotopic⟩ := based_punctured_loop_has_marked_word based y hy
  have undo : (β.symm.trans (β.trans γ)).Homotopic γ :=
    (Path.Homotopic.trans_assoc _ _ _).symm.trans
      (((Path.Homotopic.symm_trans β).hcomp (Path.Homotopic.refl γ)).trans
        (Path.Homotopic.refl_trans γ))
  exact ⟨word, ⟨(Path.Homotopy.toClosedLoopHomotopy homotopic.symm.some).trans
    ((closedLoopTransSwap (β.trans γ) β.symm).trans
      (Path.Homotopy.toClosedLoopHomotopy undo.some))⟩⟩

end

end KiwiLean.R400.LambdaWordExistence
