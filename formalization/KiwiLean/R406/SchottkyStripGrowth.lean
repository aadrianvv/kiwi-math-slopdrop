import KiwiLean.R406.SchottkyStripStep

/-! Iterating the strip estimate gives the optimal growth exponent on its central line. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Complex
open scoped Topology

namespace Schottky

open Scaling

theorem strip_growth {ρ a c : ℝ} (p : 0 < ρ) (e : ρ*a = Real.pi/2) (cp : ρ < c)
    {F : ℂ → ℂ} (d : DifferentiableOn ℂ F (strip a))
    (h : ∀ z ∈ strip a, F z ≠ 0 ∧ F z ≠ 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ x : ℝ, 0 ≤ x → |height (F x)| ≤ B * Real.exp (c*x) := by
  have ap : 0 < a := pos_of_mul_pos_right (e.symm ▸ half_pos Real.pi_pos) p.le
  have m : MapsTo ofReal (Icc 0 1) (strip a) := fun x _ => by simp [strip,ap]
  have ct : ContinuousOn (fun x : ℝ => height (F x)) (Icc 0 1) :=
    (((d.continuousOn.comp continuous_ofReal.continuousOn m).norm.log
      (fun x hx => norm_ne_zero_iff.mpr (h x (m hx)).1)).div_const _)
  obtain ⟨K,b⟩ := isCompact_Icc.exists_bound_of_continuousOn ct
  obtain ⟨C,st⟩ := strip_step p e cp
  let B := max 1 (max K C)
  have bp : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have cb : 0 < c := p.trans cp
  have low (x : ℝ) (hx : 0 ≤ x) : B ≤ B * Real.exp (c*x) :=
    le_mul_of_one_le_right bp.le (Real.one_le_exp (by positivity))
  refine ⟨B,bp,fun x hx => ?_⟩
  let t := x - ⌊x⌋₊
  have ht : t ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr (Nat.floor_le hx),by unfold t; linarith [Nat.lt_floor_add_one x]⟩
  have aux (n : ℕ) : |height (F ↑(t+n))| ≤ B * Real.exp (c*(t+n)) := by
    induction n with
    | zero =>
      simp only [Nat.cast_zero,add_zero]
      have k := b t ht
      rw [Real.norm_eq_abs] at k
      exact k.trans ((le_max_of_le_right (le_max_left _ _)).trans (low t ht.1))
    | succ n ih =>
      rw [Nat.cast_succ,←add_assoc]
      refine (st F d h (t+n)).trans (max_le ?_ ?_)
      · exact (le_max_of_le_right (le_max_right _ _)).trans
          (low _ (add_nonneg (add_nonneg ht.1 (Nat.cast_nonneg _)) zero_le_one))
      · apply (mul_le_mul_of_nonneg_left ih (Real.exp_pos c).le).trans
        rw [mul_add c (t+n),mul_one,Real.exp_add]
        exact le_of_eq (by ring)
  simpa only [show t + ⌊x⌋₊ = x from sub_add_cancel _ _] using aux ⌊x⌋₊

#print axioms strip_growth
end Schottky
end KiwiLean.R406
