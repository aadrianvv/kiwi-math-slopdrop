import KiwiLean.S0009.TwinPrice
import Mathlib.MeasureTheory.Measure.Restrict

/-! A common return comparison for stopped drift and geometric
killing. Only the cost of reaching a site for the first time differs. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter MeasureTheory
open scoped Topology
open scoped ENNReal

lemma tick_mark_prefix {z : ℤ} {w : Word} {n : ℕ} (h : n+1 ≤ localCount w z) :
    ∃ u ∈ Tick {z} 1, ∃ v ∈ Tick {0} n, ∃ q, u++v++q=w := by
  obtain ⟨r,hr,q,rfl⟩ := tick_split (S := {z}) h
  rw [Nat.add_comm n,show 1+n = (0+1)+n by omega,tick_join] at hr
  obtain ⟨u,hu,v,hv,rfl⟩ := hr
  exact ⟨u,hu,v,hv,q,rfl⟩

namespace Tilt
variable (V : Tilt)

def Reaches (μ : Measure Word) (b : ℤ → ℝ) : Prop :=
  ∀ (z : ℤ) (A : Set Word), Stop A → (∀ w ∈ A, tip w = 0) →
    μ.real (join (join (Tick {z} 1) A) univ) ≤ b z * V.killed.law.real A

lemma reach_drift {D : Set Word} (h : Stop D) :
    V.Reaches (V.drift.law.restrict D) (fun _ => 1) := by
  intro z A g e
  have K := (tick_stop {z} 1).join g
  let B := join (Tick {z} 1) A
  have L : V.drift.law (join B univ ∩ D) ≤ V.drift.law B := by
    refine V.drift.stop_prefix K (h.subset inter_subset_right) ?_
    rintro _ ⟨⟨u,hu,v,_,rfl⟩,_⟩
    exact ⟨u,hu,v,rfl⟩
  rw [measureReal_def,Measure.restrict_apply (word_meas _),one_mul]
  apply (ENNReal.toReal_mono (V.drift.finite K) L).trans
  change V.drift.law.real B ≤ _
  unfold B
  rw [V.drift.join_real (tick_stop _ _),V.law_real e,zpow_zero,one_mul]
  exact mul_le_of_le_one_left measureReal_nonneg (V.drift.stop_real (tick_stop _ _))

def experiment : Measure Word := ENNReal.ofReal (1-V.survival) • V.killed.law

instance finite_killed : IsFiniteMeasure V.killed.law :=
  V.killed.is_finite (by rw [V.survival_eq];exact V.survival_lt)

instance prob : IsProbabilityMeasure V.experiment := by
  constructor
  rw [experiment,Measure.smul_apply,smul_eq_mul,Coin.whole,survival_eq,
    ENNReal.ofReal_sub _ V.survival_pos.le,ENNReal.ofReal_one]
  exact ENNReal.mul_inv_cancel (tsub_pos_of_lt (ENNReal.ofReal_lt_one.mpr V.survival_lt)).ne'
    (ne_of_lt ((tsub_le_self).trans_lt ENNReal.one_lt_top))

lemma before_kill {A : Set Word} (a : Stop A) :
    V.experiment (join A univ) = V.killed.law A := by
  have E := measure_univ (μ := V.experiment)
  rw [experiment, Measure.smul_apply,smul_eq_mul] at E
  rw [experiment,Measure.smul_apply,smul_eq_mul,Coin.join_law _ a,
    mul_left_comm,E,mul_one]

lemma reach_killed : V.Reaches V.experiment V.corr := by
  intro z A h _
  rw [measureReal_def,V.before_kill ((tick_stop _ _).join h)]
  change V.killed.law.real (join _ A) ≤ _
  rw [Coin.join_real _ (tick_stop _ _)]
  apply mul_le_mul_of_nonneg_right _ measureReal_nonneg
  rcases eq_or_ne z 0 with rfl|e
  · simpa only [corr,Int.natAbs_zero,pow_zero] using V.killed.stop_real (tick_stop {0} 1)
  rw [←pass_tick e,V.killed_pass]
  exact le_rfl

end Tilt
end KiwiLean.S0009
