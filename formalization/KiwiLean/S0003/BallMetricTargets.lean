import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic
/-! Genuine physical target transfer under one-sided metric distortion.
The contraction of the disk radius costs K to the capacity power,
but the *relative center separation pays no further K*. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Metric Set
variable {H X:Type*} [PseudoMetricSpace H] [PseudoMetricSpace X]

theorem physical_targets_and_separation (φ:H→X) (a b:H) (U:Set H)
    {r K:ℝ} (rp:0<r) (kp:0<K) (incl:closedBall a (r/K) ∪ closedBall b (r/K) ⊆ U)
    (lip:∀x∈U,∀y∈U,dist (φ x) (φ y)≤K*dist x y) :
    MapsTo φ (closedBall a (r/K) ∪ closedBall b (r/K)) (closedBall (φ a) r ∪ closedBall (φ b) r) ∧
    min (dist (φ a) (φ b)/r) 1 ≤ min (dist a b/(r/K)) 1 :=by
  have p:0<r/K:=div_pos rp kp
  have ha:a∈U:=incl (Or.inl (mem_closedBall_self p.le))
  have hb:b∈U:=incl (Or.inr (mem_closedBall_self p.le))
  have cut:K*(r/K)=r:=by field_simp
  constructor
  · intro x hx
    have hu:=incl hx
    rcases hx with hx|hx
    · exact Or.inl (mem_closedBall.mpr ((lip x hu a ha).trans
        ((mul_le_mul_of_nonneg_left (mem_closedBall.mp hx) kp.le).trans_eq cut)))
    · exact Or.inr (mem_closedBall.mpr ((lip x hu b hb).trans
        ((mul_le_mul_of_nonneg_left (mem_closedBall.mp hx) kp.le).trans_eq cut)))
  · apply min_le_min_right
    calc
      _ ≤ K*dist a b/r:=div_le_div_of_nonneg_right (lip a ha b hb) rp.le
      _ = _ :=by rw [div_div_eq_mul_div]; ring

#print axioms physical_targets_and_separation
end KiwiLean.S0003
