import KiwiLean.R400.FixedOppositeCover
import KiwiLean.R400.FixedMarkedFactorization

/-!
# The original order-counted fixed problem has the required unit factors

Keep the simple zero and the two 1-points as three slots. Their
indicator functions add, so a repeated slot means actual order two.
Taking a divided slope at a listed mark removes its indicator from
the analytic order at every point of the disk. Applying this twice
handles both the distinct and coincident cases in the same argument.
-/

namespace KiwiLean.R400.FixedExactOrders

open Metric Set Function
open FixedOppositeCover FixedOppositeRemovableLift FixedMarkedFactorization
open scoped Topology

noncomputable section

def slot (a z : ℂ) : ℕ∞ := if z = a then 1 else 0

/-- All orders on the disk, not a local lower bound at three points. -/
structure Exact (f : ℂ → ℂ) (a b c : ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ f unitDisk
  markA : a ∈ unitDisk
  markB : b ∈ unitDisk
  markC : c ∈ unitDisk
  zeros : ∀ z ∈ unitDisk, analyticOrderAt f z = slot a z
  ones : ∀ z ∈ unitDisk, analyticOrderAt (fun w => f w - 1) z = slot b z + slot c z

private theorem slot_order (a z : ℂ) : analyticOrderAt (· - a) z = slot a z := by
  by_cases eq : z = a
  · subst z
    simp [slot]
  · simp [slot, eq, analyticOrderAt_id_sub_const_of_ne eq]

private theorem remove_slot {f : ℂ → ℂ} {a : ℂ} {orders : ℂ → ℕ∞}
    (analytic : AnalyticOnNhd ℂ f unitDisk) (inside : a ∈ unitDisk)
    (ord : ∀ z ∈ unitDisk, analyticOrderAt f z = slot a z + orders z) :
    AnalyticOnNhd ℂ (dslope f a) unitDisk ∧
    (∀ z ∈ unitDisk, analyticOrderAt (dslope f a) z = orders z) ∧
    (∀ z, f z = (z-a)*dslope f a z) := by
  have zero : f a = 0 := by
    apply apply_eq_zero_of_analyticOrderAt_ne_zero
    rw [ord _ inside]
    simp [slot]
  have ag := ((Complex.differentiableOn_dslope (isOpen_ball.mem_nhds inside)).mpr
    analytic.differentiableOn).analyticOnNhd isOpen_ball
  have identity : f = (· - a) * dslope f a := by
    funext z
    exact (sub_smul_dslope_of_zero zero z).symm
  refine ⟨ag, ?_, fun z => congrFun identity z⟩
  intro z hz
  have sum : slot a z + analyticOrderAt (dslope f a) z = slot a z + orders z := by
    have differ : AnalyticAt ℂ (· - a) z := analyticAt_id.sub analyticAt_const
    rw [← slot_order, ← analyticOrderAt_mul differ (ag z hz), ← identity,
      ord _ hz, slot_order]
  exact WithTop.add_left_cancel (α := ℕ) (x := slot a z)
    (by change slot a z ≠ ⊤; unfold slot; split <;> simp) sum

/-- The nonvanishing functions for all fixed-count candidates are
concrete divided slopes on the full open disk. -/
theorem Exact.factors {f : ℂ → ℂ} {a b c : ℂ} (data : Exact f a b c) :
    SeparatedFactors 1 f a b c (dslope f a) (dslope (dslope (fun z => f z - 1) b) c) := by
  obtain ⟨ag, gn, geq⟩ := remove_slot (orders := fun _ => 0) data.analytic data.markA
    (fun z hz => (data.zeros z hz).trans (add_zero _).symm)
  have shifted : AnalyticOnNhd ℂ (fun z => f z - 1) unitDisk :=
    fun z hz => (data.analytic z hz).sub analyticAt_const
  obtain ⟨ab, bn, beq⟩ := remove_slot (orders := slot c) shifted data.markB data.ones
  obtain ⟨ac, cn, ceq⟩ := remove_slot (orders := fun _ => 0) ab data.markC
    (fun z hz => (bn z hz).trans (add_zero _).symm)
  refine ⟨ag, ac, fun z hz => (ag z hz).analyticOrderAt_eq_zero.mp (gn z hz),
    fun z hz => (ac z hz).analyticOrderAt_eq_zero.mp (cn z hz), fun z _ => geq z, ?_⟩
  intro z _
  rw [beq z, ceq z, mul_assoc]

/-- The complement of a normalized comparison pair is itself a
candidate for the exact order-counted fixed problem. -/
theorem exact_complement {μ : ℝ} {h : ℂ → ℂ} (q : Pair μ h) :
    Exact (fun z => 1-h z) (μ:ℂ) (-(μ:ℂ)) (-(μ:ℂ)) := by
  refine ⟨fun z hz => analyticAt_const.sub (q.analytic z hz),
    q.right_inside, q.left_inside, q.left_inside, ?_, ?_⟩
  · intro z hz
    have neg : (fun w => 1 - h w) = -(fun w => h w - 1) :=
      funext fun _ => (neg_sub _ _).symm
    rw [neg, analyticOrderAt_neg]
    by_cases eq : z = (μ:ℂ)
    · subst z
      simp only [q.right_order, slot, ite_true, Nat.cast_one]
    · rw [slot, ite_eq_right eq]
      exact ((q.analytic z hz).sub analyticAt_const).analyticOrderAt_eq_zero.mpr
        (sub_ne_zero.mpr (fun hit => eq (q.one_only z hz hit)))
  · intro z hz
    have neg : (fun w => 1 - h w - 1) = -h := by
      funext w
      simp
    rw [neg, analyticOrderAt_neg]
    by_cases eq : z = -(μ:ℂ)
    · subst z
      rw [q.left_order]
      norm_num [slot]
    · simp only [slot, ite_eq_right eq, add_zero]
      exact (q.analytic z hz).analyticOrderAt_eq_zero.mpr (fun hit => eq (q.zero_only z hz hit))

end
end KiwiLean.R400.FixedExactOrders
