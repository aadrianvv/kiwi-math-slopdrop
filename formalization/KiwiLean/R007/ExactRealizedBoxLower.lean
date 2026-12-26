import KiwiLean.R007.ExactTwoEarlyMarkedLaws
import KiwiLean.R007.ExactTwoAreaOrderUpper

/-! A lower bound only on records attained by the two actual pairs.
Keeping the true tolerances avoids requiring the late estimate for
unrealizable records created by rounding them to zero. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Set SideCLT Temperature PartitionSmooth
open scoped ENNReal Topology

theorem realized_box_lower (q : Tilt) (n L u v : ℕ) (lp : 0 < L)
    (B : Set EarlyWingMark) (bm : MeasurableSet B) {p : ℝ} (hp : 0 ≤ p)
    (late : ∀ x y : ArrayPair L, earlyTriple lp (x.1,y.1) ∈ B → earlyTriple lp (y.2,x.2) ∈ B →
      p ≤ ((tailPairLaw q L u).prod (tailPairLaw q L v)).real (late5Event n L (earlyFive lp x y))) :
    p * ((earlyLaw q lp).real B)^2 ≤ (sidePairPrice q (L+u) (L+v) n).toReal := by
  let μ := (pairLaw q L).prod (pairLaw q L)
  let F := fun w : ArrayPair L × ArrayPair L => Prod.map (earlyTriple lp) (earlyTriple lp) (orientFour w)
  let S := F ⁻¹' (B ×ˢ B)
  have pres : MeasurePreserving F μ ((earlyLaw q lp).prod (earlyLaw q lp)) := original_early_pair q lp
  have sm : MeasurableSet S := pres.measurable (bm.prod bm)
  have : IsProbabilityMeasure (earlyLaw q lp) :=
    (Measure.isProbabilityMeasure_map_iff (μ := pairLaw q L)
      (f := earlyTriple lp) (measurable_of_countable _).aemeasurable).mpr inferInstance
  have mass : μ S = ((earlyLaw q lp) B)^2 := by
    rw [show μ S = _ from pres.measure_preimage (bm.prod bm).nullMeasurableSet,
        Measure.prod_prod, pow_two]
  let K := fun w : ArrayPair L × ArrayPair L =>
    ((tailPairLaw q L u).prod (tailPairLaw q L v)) (late5Event n L (earlyFive lp w.1 w.2))
  have floor : ∀ w ∈ S, ENNReal.ofReal p ≤ K w := by
    intro w hw
    exact (ENNReal.ofReal_le_ofReal (late w.1 w.2 hw.1 hw.2)).trans ENNReal.ofReal_toReal_le
  have le : ENNReal.ofReal p * ((earlyLaw q lp) B)^2 ≤ sidePairPrice q (L+u) (L+v) n := by
    calc
      _ = ∫⁻ _ in S, ENNReal.ofReal p ∂μ := by rw [lintegral_const, Measure.restrict_apply_univ, mass]
      _ ≤ ∫⁻ w in S, K w ∂μ := setLIntegral_mono' sm floor
      _ ≤ ∫⁻ w, K w ∂μ := setLIntegral_le_lintegral _ _
      _ = _ := (genuine_five_price q n L u v lp).symm
  have lt : sidePairPrice q (L+u) (L+v) n ≠ ∞ :=
    measure_ne_top ((pairLaw q (L+u)).prod (pairLaw q (L+v))) _
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hp, measureReal_def]
    using ENNReal.toReal_mono lt le

#print axioms realized_box_lower
end KiwiLean.R007.BlockFourier.MacroBridge
