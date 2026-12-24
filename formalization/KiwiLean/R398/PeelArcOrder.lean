import KiwiLean.R398.PeelEndpointSign

/-!
# Retained and swallowed marks become signed angular impulses

The sign in the swallowed case is derived from the order of the
old swallowed mark relative to the old endpoint, the corresponding
boundary equality and the support of the new replacement arc. The
new endpoint need not be separated from that support.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.Transition

open Set Filter MeasureTheory Metric Real
open scoped Topology
noncomputable section

variable {u δ : ℝ} (T : Transition u δ)

def Forward (a b : ℝ) : Prop :=
  |b-a| ≤ u ∧ u ≤ b ∧ T.F (ray b) = ray a ∧ T.Outside b

def Before (b : ℝ) : Prop :=
  ∀ t ∈ Ioc (-π) π, ‖T.g (ray t)‖ < 1 → -t ≤ b

def Swallowed (a b : ℝ) : Prop :=
  |a| ≤ u ∧ T.Before b ∧ ∃ x : ℝ, a ≤ x ∧ |b-x| ≤ u ∧ T.F (ray (-b)) = ray (-x)

def Other (a b : ℝ) : Prop :=
  |b-a| ≤ u ∧ ((T.F (ray (-b)) = ray (-a) ∧ T.Outside (-b) ∧ (a ≤ 1 → T.Before b)) ∨
    T.Swallowed a b)

theorem forwards {a b : ℝ} (tiny : u ≤ 1/100) (h : T.Forward a b) :
    T.arc.carries 1 a b := by
  obtain ⟨step,large,same,away⟩ := h
  refine ⟨step,?_,?_⟩
  · filter_upwards [T.arc.support] with t ht
    exact fun _ => by linarith only [(abs_le.mp ht).2,large]
  · simp only [one_mul]
    exact (T.retained tiny step same).symm.trans (T.logarithm.angle away.away)

theorem swallowed_sign {a b : ℝ} (tiny : u ≤ 1/100) (jump : |b-a| ≤ u)
    (h : T.Swallowed a b) : a ≤ b := by
  obtain ⟨low,side,x,le,step,same⟩ := h
  have move : |-b- -x| ≤ u := by rwa [show -b- -x = -(b-x) by ring,abs_neg]
  have sign : (T.logarithm.H (ray (-b))).im ≤ 0 := by
    apply T.logarithm.endpoint_sign
    filter_upwards [T.ae_open] with t ht
    refine ⟨by linarith only [side t ht.1 ht.2],?_⟩
    linarith only [(abs_le.mp (T.support t ht.1 ht.2)).2,(abs_le.mp jump).2,
      (abs_le.mp low).2,tiny,two_le_pi]
  rw [T.retained tiny move same] at sign
  linarith only [le,sign]

theorem other {a b : ℝ} (tiny : u ≤ 1/100) (h : T.Other a b) : T.arc.reflects a b := by
  obtain ⟨step,⟨same,away,side⟩|lost⟩ := h
  · left
    refine ⟨step,?_,?_⟩
    · change ∀ᵐ t ∂T.logarithm.measure, a ≤ 1 → -1*t ≤ b
      filter_upwards [T.ae_open] with t ht
      intro low
      rw [neg_one_mul]
      exact side low t ht.1 ht.2
    · have move : |-b- -a| ≤ u := by rwa [show -b- -a = -(b-a) by ring,abs_neg]
      change b-a = ∫ t, kernel (b-(-1)*t) ∂T.logarithm.measure
      rw [← T.logarithm.reverse_angle away.away,T.retained tiny move same]
      ring
  · exact Or.inr ⟨step,lost.1,T.swallowed_sign tiny step lost⟩

end
end KiwiLean.R398.Arm.Transform.Stop.Peel.Transition
