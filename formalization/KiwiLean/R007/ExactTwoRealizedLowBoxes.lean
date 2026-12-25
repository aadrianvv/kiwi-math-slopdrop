import KiwiLean.R007.ExactTwoSideBoxFloor
/-! Genuine lower gluing from a bound on *realized* compact records,
rather than an invented pair of arrays with both minima reset to zero.
Both size atoms are kept and the two real low probabilities multiply. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped ENNReal Topology
def pairedLowRecords {L:ℕ}(lp:0<L)(w:ArrayPair L×ArrayPair L):EarlyWingMark×EarlyWingMark:=
  Prod.map (earlyTriple lp) (earlyTriple lp) (orientFour w)
theorem realized_box_pair_lower (q:Tilt)(n L u v:ℕ)(lp:0<L)(B:Set EarlyWingMark)(bm:MeasurableSet B)
    (price:ℝ≥0∞)
    (late:∀w:ArrayPair L×ArrayPair L,pairedLowRecords lp w∈B×ˢB→
      price≤((tailPairLaw q L u).prod (tailPairLaw q L v)) (late5Event n L (earlyFive lp w.1 w.2))):
    price*((earlyLaw q lp) B)^2≤sidePairPrice q (L+u) (L+v) n:=by
  have :IsProbabilityMeasure (earlyLaw q lp):=(Measure.isProbabilityMeasure_map_iff (μ:=pairLaw q L) (f:=earlyTriple lp) (measurable_of_countable _).aemeasurable).mpr inferInstance
  let μ:=(pairLaw q L).prod (pairLaw q L)
  let A:=(pairedLowRecords lp) ⁻¹' (B×ˢB)
  have am:MeasurableSet A:=(Set.to_countable _).measurableSet
  have E:μ A=((earlyLaw q lp) B)^2:=by
    change μ ((fun w=>Prod.map (earlyTriple lp) (earlyTriple lp) (orientFour w)) ⁻¹' (B×ˢB))=_
    rw [(original_early_pair q lp).measure_preimage (bm.prod bm).nullMeasurableSet,Measure.prod_prod,pow_two]
  let K:=fun w:ArrayPair L×ArrayPair L=>((tailPairLaw q L u).prod (tailPairLaw q L v)) (late5Event n L (earlyFive lp w.1 w.2))
  change _≤((pairLaw q (L+u)).prod (pairLaw q (L+v))) {z|
    (sizeOfArrays (L+u) z.1=n ∧ sizeOfArrays (L+v) z.2=n) ∧ Dominates (DurfeeCode.mk (L+u) z.1).shape (DurfeeCode.mk (L+v) z.2).shape}
  rw [genuine_five_price q n L u v lp]
  calc price*((earlyLaw q lp) B)^2=∫⁻ _ in A,price ∂μ:=by rw [lintegral_const,Measure.restrict_apply_univ,E]
       _≤∫⁻w in A,K w ∂μ:=setLIntegral_mono' am (fun w h=>late w h)
       _≤∫⁻w,K w ∂μ:=setLIntegral_le_lintegral _ _
#print axioms realized_box_pair_lower
end KiwiLean.R007.BlockFourier.MacroBridge

