import KiwiLean.R406.SchottkyDirection

/-! Schottky growth on a half-strip. The exceptional bounded initial
region disappears by using a smaller chart disk in the translation step. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Real
open scoped Topology ComplexConjugate
open Metric Scaling

namespace Schottky

theorem tail_step {ρ a c : ℝ} (p : 0 < ρ) (e : ρ*a = π/2) (cp : ρ < c)
    {F : ℂ → ℂ} (d : Differentiable ℂ F) {T : ℝ}
    (h : ∀ z ∈ strip a, T ≤ z.re → F z ≠ 0 ∧ F z ≠ 1) :
    ∃ C : ℝ, ∀ᶠ x : ℝ in atTop,
      |height (F ↑(x+1))| ≤ max C (exp c * |height (F x)|) := by
  obtain ⟨r,sr,r1,rc⟩ := choose_radius p cp
  obtain ⟨R,rr,rl⟩ := exists_between r1
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0:ℂ) R).exists_bound_of_continuousOn
    ((stripMap_diff ρ 0).continuousOn.mono (closedBall_subset_ball rl))
  have sp := (step_bounds p).1
  refine ⟨loss r R,?_⟩
  filter_upwards [eventually_ge_atTop (T+M)] with x hx
  have E (z : ℂ) (hz : z ∈ ball (0:ℂ) R) : T ≤ (stripMap ρ x z).re := by
    have H := (Complex.abs_re_le_norm _).trans (hM z (ball_subset_closedBall hz))
    have L := (abs_le.mp H).1
    simp only [stripMap,Complex.ofReal_zero,zero_add,Complex.add_re,Complex.ofReal_re] at L ⊢
    linarith
  have A := sharp (sp.trans sr) rr
    (d.comp_differentiableOn ((stripMap_diff ρ x).mono (ball_subset_ball rl.le)))
    (fun z hz => h _ (stripMap_mem p e x (ball_subset_ball rl.le hz)) (E z hz))
    (z := step ρ) (by rwa [Complex.norm_real,norm_eq_abs,abs_of_pos sp])
  simp only [Function.comp_apply,stripMap_step p,stripMap_zero,Complex.norm_real,norm_eq_abs,
    abs_of_pos sp] at A
  exact A.trans (max_le_max le_rfl (mul_le_mul_of_nonneg_right rc.le (abs_nonneg _)))

theorem tail_growth {ρ a c : ℝ} (p : 0 < ρ) (e : ρ*a = π/2) (cp : ρ < c)
    {F : ℂ → ℂ} (d : Differentiable ℂ F) {T : ℝ}
    (h : ∀ z ∈ strip a, T ≤ z.re → F z ≠ 0 ∧ F z ≠ 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ x : ℝ in atTop, |height (F x)| ≤ B * exp (c*x) := by
  have ap : 0 < a := pos_of_mul_pos_right (e.symm ▸ half_pos pi_pos) p.le
  obtain ⟨C,H⟩ := tail_step p e cp d h
  obtain ⟨X,hX⟩ := eventually_atTop.1
    (H.and ((eventually_ge_atTop T).and (eventually_ge_atTop 0)))
  have tx := (hX X le_rfl).2.1
  have xp := (hX X le_rfl).2.2
  have ct : ContinuousOn (fun x : ℝ => height (F x)) (Icc X (X+1)) :=
    (((d.continuous.comp Complex.continuous_ofReal).continuousOn.norm.log
      (fun x hx => norm_ne_zero_iff.mpr (h x (by simp [strip,ap]) (tx.trans hx.1)).1)).div_const _)
  obtain ⟨K,b⟩ := isCompact_Icc.exists_bound_of_continuousOn ct
  let B := max 1 (max K C)
  have bp : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  have cb := p.trans cp
  have low (x : ℝ) (hx : 0 ≤ x) : B ≤ B * exp (c*x) :=
    le_mul_of_one_le_right bp.le (one_le_exp (by positivity))
  refine ⟨B,bp,?_⟩
  filter_upwards [eventually_ge_atTop X] with x hx
  let t := x - ⌊x-X⌋₊
  have ht : t ∈ Icc X (X+1) := by
    unfold t
    constructor <;> linarith [Nat.floor_le (sub_nonneg.mpr hx),Nat.lt_floor_add_one (x-X)]
  have tp := xp.trans ht.1
  have aux (n : ℕ) : |height (F ↑(t+n))| ≤ B * exp (c*(t+n)) := by
    induction n with
    | zero =>
      simp only [Nat.cast_zero,add_zero]
      have k := b t ht
      rw [norm_eq_abs] at k
      exact k.trans ((le_max_of_le_right (le_max_left _ _)).trans (low t tp))
    | succ n ih =>
      simp only [Nat.cast_succ,←add_assoc]
      refine (hX (t+n) (ht.1.trans (le_add_of_nonneg_right (Nat.cast_nonneg _)))).1.trans
        (max_le ?_ ?_)
      · exact (le_max_of_le_right (le_max_right _ _)).trans
          (low _ (add_nonneg (add_nonneg tp (Nat.cast_nonneg _)) zero_le_one))
      apply (mul_le_mul_of_nonneg_left ih (exp_pos c).le).trans
      rw [mul_add c (t+n),mul_one,exp_add]
      exact le_of_eq (by ring)
  simpa only [show t + ⌊x-X⌋₊ = x from sub_add_cancel _ _] using aux ⌊x-X⌋₊

end Schottky
end KiwiLean.R406
