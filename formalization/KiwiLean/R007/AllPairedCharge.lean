import KiwiLean.R007.FullPairedCharge
import Mathlib.MeasureTheory.Measure.WithDensity
/-! Globalize the charged unequal-side ballot identity to the original
two independent uniform partitions, allowing *either* order of their
Durfee sides. Transposition and exchange preserve the ordered answer. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

def commonEvent (a b n:ℕ):Set (ArrayPair a × ArrayPair b):=
  {z|(sizeOfArrays a z.1=n ∧ sizeOfArrays b z.2=n) ∧
    Dominates (DurfeeCode.mk a z.1).shape (DurfeeCode.mk b z.2).shape}
def sidePairPrice (q:Tilt) (a b n:ℕ):ℝ≥0∞:=
  ((pairLaw q a).prod (pairLaw q b)) (commonEvent a b n)
open Classical in
def bridgeIntegral (q:Tilt) (d w n:ℕ):ℝ≥0∞:=
  ∫⁻t, ∫⁻z, (if driftSafe z t ∧ rightGap z t d-leftGap z t d=(sizeOfArrays w t:ℤ) then
         pairLaw (squaredTilt q) d {l|rightBase z+commonCharge l=n} else 0)
         ∂((contrastLaw q d).prod (contrastLaw q d)) ∂tailPairLaw q d w

theorem swap_size {a:ℕ} (x:ArrayPair a):sizeOfArrays a x.swap=sizeOfArrays a x:=by
  change a^2+arrayMass x.2+arrayMass x.1=a^2+arrayMass x.1+arrayMass x.2;omega

def dualSwap {a b:ℕ} (z:ArrayPair a × ArrayPair b):ArrayPair b × ArrayPair a:=(z.2.swap,z.1.swap)
theorem maps_dual (q:Tilt) (a b:ℕ):
    MeasurePreserving (@dualSwap a b) ((pairLaw q a).prod (pairLaw q b)) ((pairLaw q b).prod (pairLaw q a)) := by
  have P(j:ℕ):MeasurePreserving Prod.swap (pairLaw q j) (pairLaw q j):=Measure.measurePreserving_swap
  exact ((P b).prod (P a)).comp Measure.measurePreserving_swap

theorem common_dual (a b n:ℕ):
    dualSwap ⁻¹' commonEvent b a n=commonEvent a b n := by
  ext z
  change ((sizeOfArrays b z.2.swap=n ∧ sizeOfArrays a z.1.swap=n) ∧ _) ↔
    (sizeOfArrays a z.1=n ∧ sizeOfArrays b z.2=n) ∧ _
  rw [swap_size,swap_size]
  by_cases H:sizeOfArrays a z.1=n ∧ sizeOfArrays b z.2=n
  · have R:=(pair_common_capped z.1 z.2 (H.1.trans H.2.symm))
    have L:=(pair_common_capped z.2.swap z.1.swap (by rw [swap_size,swap_size];exact H.2.trans H.1.symm))
    change ((_ ∧ _) ∧ Dominates (DurfeeCode.mk b z.2.swap).shape (DurfeeCode.mk a z.1.swap).shape) ↔ _
    rw [R,L,min_comm b a]
    simp only [H.1,H.2,and_self,true_and,Prod.fst_swap,Prod.snd_swap]
    exact and_comm
  · tauto

theorem pair_price_comm (q:Tilt) (a b n:ℕ):
    sidePairPrice q a b n=sidePairPrice q b a n:=by
  unfold sidePairPrice
  rw [←common_dual a b n]
  exact (maps_dual q a b).measure_preimage (Set.to_countable _).measurableSet.nullMeasurableSet

theorem pair_price_fold (q:Tilt) (a b n:ℕ):
    sidePairPrice q a b n=bridgeIntegral q (min a b) (max a b-min a b) n := by
  have H (s t:ℕ):sidePairPrice q (s+t) s n=bridgeIntegral q s t n:=by
    classical
    simpa only [sidePairPrice,commonEvent,bridgeIntegral] using actual_unequal_paired_price q s t n
  rcases le_total b a with h|h
  · rw [min_eq_right h,max_eq_left h]
    simpa only [show b+(a-b)=a by omega] using H b (a-b)
  · rw [min_eq_left h,max_eq_right h]
    exact (pair_price_comm q a b n).trans (by simpa only [show a+(b-a)=b by omega] using H a (b-a))

def pairAtSize (n:ℕ):Set (DurfeeCode × DurfeeCode):=
  {z|(z.1.area=n ∧ z.2.area=n) ∧ Dominates z.1.shape z.2.shape}

theorem mixed_pair_law (q:Tilt) (n:ℕ):
    ((boltzLaw q).prod (boltzLaw q)) (pairAtSize n)=
    (ENNReal.ofReal (normalizer q))⁻¹*((ENNReal.ofReal (normalizer q))⁻¹*
      ∑'j:ℕ×ℕ,ENNReal.ofReal (sideWeight q j.1)*(ENNReal.ofReal (sideWeight q j.2)*
        sidePairPrice q j.1 j.2 n)) := by
  rw [boltzLaw,Measure.prod_smul_left,Measure.prod_smul_right,
    Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul,boltzWeight,
    Measure.prod_sum,Measure.sum_apply _ MeasurableSet.of_discrete]
  congr 2
  apply tsum_congr;intro j
  rw [Measure.prod_smul_left,Measure.prod_smul_right,Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul,
    atSide,atSide,Measure.map_prod_map _ _ (measurable_of_countable _) (measurable_of_countable _),
    Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete]
  rfl

theorem global_unequal_bridge (q:Tilt) (n:ℕ):
    orderedProbability n=
      ((boltzLaw q) (atArea n))⁻¹*(((boltzLaw q) (atArea n))⁻¹*
      ((ENNReal.ofReal (normalizer q))⁻¹*((ENNReal.ofReal (normalizer q))⁻¹*
        ∑'j:ℕ×ℕ,ENNReal.ofReal (sideWeight q j.1)*(ENNReal.ofReal (sideWeight q j.2)*
          bridgeIntegral q (min j.1 j.2) (max j.1 j.2-min j.1 j.2) n)))) := by
  rw [comparison_conditional_probability q n,ProbabilityTheory.cond,Measure.prod_smul_left,Measure.prod_smul_right,
    Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul,Measure.prod_restrict,
    Measure.restrict_apply MeasurableSet.of_discrete]
  have E:{z:DurfeeCode×DurfeeCode|testPair z} ∩ (atArea n ×ˢ atArea n)=pairAtSize n:=by
    ext z;change (testPair z ∧ (z.1.area=n ∧ z.2.area=n)) ↔ (_ ∧ _)
    constructor
    · rintro ⟨h,hh⟩;exact ⟨hh,(pair_array_comparison z.1 z.2 (hh.1.trans hh.2.symm)).mpr h⟩
    · rintro ⟨hh,h⟩;exact ⟨(pair_array_comparison z.1 z.2 (hh.1.trans hh.2.symm)).mp h,hh⟩
  rw [E,mixed_pair_law]
  simp_rw [pair_price_fold]

#print axioms pair_price_comm
#print axioms global_unequal_bridge
end KiwiLean.R007.BlockFourier
