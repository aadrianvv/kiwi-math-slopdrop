import KiwiLean.S0047.SubrangeTransport
import KiwiLean.S0047.ShiftedSignedSeed
import OAI.RepresentationTheory.Saxl.Main
/-! Unconditional signed (as opposed to ordinary) horizontal induction for actual
staircase cyclic words. The precise exchange sign of the retained smaller target
survives a one-row cut; in particular a double constituent stays double. -/
namespace KiwiLean.S0047.Cut
noncomputable section
open OAI.Saxl
open scoped TensorProduct

theorem signed_horizontal_cut (h : ℕ) {μ ν : YoungDiagram}
    (t : Tableau (staircase (h+1)).card μ) (r : Tableau (staircase h).card ν)
    (ss : HorizontalStrip ν μ) (p : Bool) (hs : HasSignedCyclic r p) :
    HasSignedCyclic t p := by
  classical
  obtain ⟨v,hv,hvF,f,hf⟩ := shifted_signed_seed h 1 r p hs
  let e := cutPositions h 1
  let u := stairBandWord h 1
  let P := fun a : Fin ((staircase (h+1)).colLen 0 * (staircase (h+1)).colLen 0) =>
    1 ≤ ((finProdFinEquiv.symm a).1).val
  have hA := cyclic_alphabet P (shiftedStairWord h 1) (shiftedStairWord_alphabet h 1) v hv
  obtain ⟨L,hL⟩ := strip_product_support (SizedStripChain.of_horizontal ss) r t e v u P hA
    (stairBandWord_alphabet h 1) f hf (fun η k hk => oneBand_support h η k hk)
  let U := cyclic (wordRep _ _) (positionProduct e v u)
  have he : pairFlip _ _ (positionProduct e v u) = flipSign ℂ p • positionProduct e v u := by
    rw [flip_positionProduct,hvF,oneBand_flip,positionProduct_smul_left]
  have hbase : positionProduct e v u ∈ cyclic (wordRep _ _) (sameHighProjection _ _ _ 1 (staircaseWord (h+1))) := by
    rw [staircase_cut_factor]
    exact product_mem_cyclic e _ u v u hv (mem_cyclic _ _)
  have hU : U ≤ (signedCutMap (h+1) 1 p).range := by
    intro w hw
    exact (signedCutMap_range _ _ _ _).mpr
      ⟨(cyclic_le _ _ _).mpr hbase hw,eigen_orbit p _ he w hw⟩
  exact subrange_support (wordRep _ _) (wordRep _ _) (spechtRep t) (signedCyclic (h+1) p)
    (signedCutMap (h+1) 1 p) U hU L hL

theorem double_horizontal_cut (h : ℕ) {μ ν : YoungDiagram}
    (t : Tableau (staircase (h+1)).card μ) (r : Tableau (staircase h).card ν)
    (ss : HorizontalStrip ν μ) (h₁ : HasSignedCyclic r true) (h₂ : HasSignedCyclic r false) :
    HasSignedCyclic t true ∧ HasSignedCyclic t false :=
  ⟨signed_horizontal_cut h t r ss true h₁,signed_horizontal_cut h t r ss false h₂⟩

#print axioms signed_horizontal_cut
#print axioms double_horizontal_cut
end
end KiwiLean.S0047.Cut
