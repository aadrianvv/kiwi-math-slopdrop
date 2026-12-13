import KiwiLean.P4a.PerronResidual
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-! Continuation of the positive resolvent. No spectral theorem or
interior point of the positive cone is required. -/
namespace KiwiLean.P4a.Perron
open MeasureTheory Set Real Filter
open scoped RealInnerProductSpace Topology
noncomputable section

variable {S : Type} [MeasurableSpace S] {μ : Measure S} {T : Op μ} {t d ε b : ℝ}

def Solves (T : Op μ) (t : ℝ) : Prop :=
  ∀ y, 0 ≤ y → ∃ x, 0 ≤ x ∧ x - t • T x = y

private theorem sum_steps (x : ℕ → V μ) (hx : ∀ n, 0 ≤ x n)
    (hn : ∀ n, ‖x (n+1)‖ ≤ (1/2:ℝ) * ‖x n‖)
    (he : ∀ n, x (n+1) - t • T (x (n+1)) = d • T (x n)) :
    ∃ z, 0 ≤ z ∧ z - (t+d) • T z = x 0 - t • T (x 0) := by
  have hs : Summable x := by
    refine Summable.of_norm_bounded ((summable_geometric_of_lt_one
      (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)).mul_right ‖x 0‖) ?_
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',mul_assoc]
      exact (hn n).trans (mul_le_mul_of_nonneg_left ih (by norm_num))
  let A : Op μ := ContinuousLinearMap.id ℝ (V μ) - t • T
  let D : Op μ := d • T
  have h : A (∑' n, x n) = A (x 0) + D (∑' n, x n) := by
    rw [A.map_tsum hs,D.map_tsum hs,(hs.mapL A).tsum_eq_zero_add]
    exact congrArg (A (x 0) + ·) (tsum_congr he)
  refine ⟨∑' n, x n,tsum_nonneg hx,?_⟩
  change (∑' n, x n) - t • T (∑' n, x n) =
    (x 0 - t • T (x 0)) + d • T (∑' n, x n) at h
  rw [add_smul,← sub_sub,h,add_sub_cancel_right]

theorem Solves.advance (hs : Solves T t) (hp : Positive T) (hd : 0 ≤ d)
    (hε : 0 < ε) (hr : ∀ x, 0 ≤ x → ε * ‖x‖ ≤ ‖x - t • T x‖)
    (hd' : d * ‖T‖ ≤ ε/2) : Solves T (t+d) := by
  intro y hy
  unfold Solves at hs
  choose! F hF he using hs
  let x : ℕ → V μ := Nat.rec (F y) (fun _ z ↦ F (d • T z))
  have hx (n : ℕ) : 0 ≤ x n := by
    induction n with
    | zero => exact hF y hy
    | succ n ih => exact hF _ (scale_nonneg hd (hp _ ih))
  have hg (n : ℕ) : x (n+1) - t • T (x (n+1)) = d • T (x n) :=
    he _ (scale_nonneg hd (hp _ (hx n)))
  have hb (n : ℕ) : ‖x (n+1)‖ ≤ (1/2:ℝ) * ‖x n‖ := by
    apply le_of_mul_le_mul_left _ hε
    refine (hr _ (hx (n+1))).trans ?_
    rw [hg,norm_smul,Real.norm_of_nonneg hd]
    refine (mul_le_mul_of_nonneg_left (T.le_opNorm _) hd).trans ?_
    rw [← mul_assoc,← mul_assoc,← div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_right hd' (norm_nonneg _)
  have hh : x 0 - t • T (x 0) = y := he _ hy
  simpa only [hh] using sum_steps x hx hb hg

theorem eigen_of_block (hc : IsCompactOperator T) (ht : Positive T)
    (hb : 0 < b) (hstop : ∀ t, b ≤ t → ¬ Solves T t) : Eig T := by
  by_contra he
  obtain ⟨ε,hε,hr⟩ := residual hc he ht hb.le
  let d := ε / 2 / (‖T‖+1)
  have hd : 0 < d := by unfold d; positivity
  have hd' : d * ‖T‖ ≤ ε/2 := by
    refine le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hd.le) ?_
    exact le_of_eq (div_mul_cancel₀ _ (by positivity))
  have ha (n : ℕ) : Solves T (n*d) := by
    induction n with
    | zero => exact fun y hy ↦ ⟨y,hy,by simp⟩
    | succ n ih =>
      have hn : (n:ℝ)*d < b := lt_of_not_ge (fun h ↦ hstop _ h ih)
      rw [Nat.cast_succ,add_mul,one_mul]
      exact ih.advance ht hd.le hε (hr _ ⟨by positivity,hn.le⟩) hd'
  obtain ⟨n,hn⟩ := exists_nat_gt (b/d)
  exact hstop _ (div_lt_iff₀ hd |>.mp hn).le (ha n)

#print axioms eigen_of_block
end
end KiwiLean.P4a.Perron
