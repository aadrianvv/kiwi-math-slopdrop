import KiwiLean.R033.SignedLaplaceDecoder
import KiwiLean.R033.SignedLaplaceProjection
import KiwiLean.R033.SignedLaplaceBounds

/-! Reconstruction on the original samples. The decoder operates on
one sign of one terminal path and works for both coefficient orders,
with the exact deterministic gap at the opposite end. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

def terminalHeight (F : FBM (1/2)) (h : ℕ) (sg : Bool) (z : DyadicWorld F) : ℝ :=
  physicalCutHeight F h (fun i => cutSign sg (z i).1) (cutClock (prefixCover h))

def signedTerminalPath (F : FBM.{0} (1/2)) (h : ℕ) (sg : Bool) (z : DyadicWorld F) :=
  laplaceDecode (physicalTerminalPath F h 0 sg z)

theorem signedTerminal_rep (F : FBM.{0} (1/2)) (h : ℕ) (sg : Bool) (z : DyadicWorld F)
    (J : ℝ) :
    let y := signedTerminalPath F h sg z
    y ∈ laplaceCompact (terminalHeight F h sg z) ∧
    laplaceObserve y = physicalTerminalPath F h 0 sg z ∧
    ∀ w, y w = rightReference F z h J sg false w / sqrt ((h:ℝ)+2) := by
  obtain ⟨a,b,ha,hb,eq⟩ := right_laplace_rep F h z sg J
  have K : laplaceRead a b ∈ laplaceCompact (terminalHeight F h sg z) :=
    ⟨a,b,ha,hb,rfl⟩
  have E : laplaceObserve (laplaceRead a b) = physicalTerminalPath F h 0 sg z := by
    ext t
    rw [physical_terminal_positive F h sg z t J]
    exact congrArg (fun x => sqrt 2 * exp (-t/2) * x) (eq (exp (-t))).symm
  have read : signedTerminalPath F h sg z = laplaceRead a b := by
    rw [signedTerminalPath,←E,laplaceDecode_observe (laplaceCompact_sub _ K)]
  dsimp only
  rw [read]
  exact ⟨K,E,fun w => (eq w).symm⟩

theorem signedTerminal_read (F : FBM.{0} (1/2)) (h : ℕ) (sg rev : Bool)
    (z : DyadicWorld F) (J w : ℝ) :
    rightReference F z h J sg rev w / sqrt ((h:ℝ)+2) =
      if rev then exp (-(w / ((h:ℝ)+2))*J) * signedTerminalPath F h sg z (-w)
      else signedTerminalPath F h sg z w := by
  cases rev
  · exact ((signedTerminal_rep F h sg z J).2.2 w).symm
  rw [ite_eq_left rfl,right_reference_flip,mul_div_assoc,(signedTerminal_rep F h sg z 0).2.2]

#print axioms signedTerminal_read
end KiwiLean.R033
