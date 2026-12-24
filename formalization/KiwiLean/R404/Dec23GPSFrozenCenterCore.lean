import KiwiLean.R404.Dec23GPSDyadicWeights
import KiwiLean.R404.Dec23GPSCenteredRiskCore

noncomputable section
open Real Set Function Finset MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators Classical
namespace KiwiLean.R404.Triangular.GPSLocal
open GPSMarks

theorem frozen_center (x : Site) (t : ℕ) (u : Config) :
    wildcard x 0 t u (fun _=>false) ↔ physicalArms x t u := by
  rw [wildcard_center]
  constructor
  · rintro ⟨v,allow,hit⟩
    exact (physical_congr (fun z hz => by
      by_contra ne;exact Bool.noConfusion (allow z (fun e => hz.2 (mem_singleton_iff.mpr e)) ne))).mp hit
  · exact fun h => ⟨u,fun _ _ bad => (bad rfl).elim,h⟩

theorem fee_mono_center (p q : Bias) (j : Site) (n t : ℕ) :
    shellFee p q j (2^n) 0 t≤shellFee p q j (2^n) 1 t := by
  unfold shellFee
  split_ifs with h
  · have H : ((siteLaw p).prod (siteLaw q)).real (armZone 0 0 (2^n/8))≤
        ((siteLaw p).prod (siteLaw q)).real (armZone 0 1 (2^n/8)) :=
      measureReal_mono (fun _ => wildcard_crop (by decide : 0≤1) (by omega) le_rfl)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left H q.property.1) measureReal_nonneg) measureReal_nonneg
  · exact le_rfl

#print axioms frozen_center
#print axioms fee_mono_center
end KiwiLean.R404.Triangular.GPSLocal
