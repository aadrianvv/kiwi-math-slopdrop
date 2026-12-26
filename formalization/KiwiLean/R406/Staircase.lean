import KiwiLean.R406.Harnack

/-! The exact phase staircase produces an additive error at most a half.
Iteration of the unweighted averaging kernel is contractive on bounded
differences, even though the count function itself diverges. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set MeasureTheory Real Filter
open scoped ENNReal Topology ComplexConjugate

structure Staircase (k N : ℝ → ℝ) : Prop where
  kernel : PhaseKernel k
  nonneg : ∀ s, 0 ≤ N s
  mono : Monotone N
  one : ∃ s, 1 ≤ N s
  int : ∀ s, Integrable (fun t => k t * N (s+t))
  error : ∀ s, |N s - average k N s| ≤ 1/2

theorem PhaseKernel.contract {k F G : ℝ → ℝ} (K : PhaseKernel k)
    {c : ℝ} (h : ∀ s, |F s - G s| ≤ c) {s : ℝ}
    (iF : Integrable (fun t => k t * F (s+t)))
    (iG : Integrable (fun t => k t * G (s+t))) :
    |average k F s - average k G s| ≤ c * (3/10) := by
  unfold average
  rw [←integral_sub iF iG,←norm_eq_abs]
  have B (t : ℝ) : ‖k t * F (s+t) - k t * G (s+t)‖ ≤ c * k t := by
    rw [←mul_sub, norm_eq_abs, abs_mul, abs_of_pos (K.pos t),mul_comm]
    exact mul_le_mul_of_nonneg_right (h _) (K.pos t).le
  have H := norm_integral_le_of_norm_le (K.integrable.const_mul c) (ae_of_all _ B)
  rwa [integral_const_mul, K.mass] at H

def smooth (k N : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => N
  | n+1 => average k (smooth k N n)

namespace Staircase
variable {k N : ℝ → ℝ} (p : Staircase k N)
include p

theorem estimate (n : ℕ) :
    (∀ s, 0 ≤ smooth k N n s) ∧ Monotone (smooth k N n) ∧
    (∀ s, |N s - smooth k N n s| ≤ 5/7) ∧
    ∀ s, Integrable (fun t => k t * smooth k N n (s+t)) := by
  induction n with
  | zero => exact ⟨p.nonneg,p.mono,fun s => by norm_num [smooth],p.int⟩
  | succ n ih =>
    obtain ⟨nn,m,b,i⟩ := ih
    have H (s : ℝ) : 0 ≤ smooth k N (n+1) s :=
      integral_nonneg (fun t => mul_nonneg (p.kernel.pos t).le (nn _))
    have M : Monotone (smooth k N (n+1)) := by
      intro x y xy
      exact integral_mono (i x) (i y)
        (fun t => mul_le_mul_of_nonneg_left (m (add_le_add_left xy t)) (p.kernel.pos t).le)
    have E (s : ℝ) : |N s - smooth k N (n+1) s| ≤ 5/7 := by
      rw [smooth]
      exact (abs_sub_le (N s) (average k N s) (average k (smooth k N n) s)).trans
        ((add_le_add (p.error s) (p.kernel.contract b (p.int s) (i s))).trans (by norm_num))
    refine ⟨H,M,E,fun s => ?_⟩
    apply ((p.int s).add (p.kernel.integrable.mul_const (5/7))).mono'
    · exact (p.kernel.continuous.measurable.mul
        (M.measurable.comp (measurable_const.add measurable_id'))).aestronglyMeasurable
    apply ae_of_all
    intro t
    rw [norm_eq_abs,abs_of_nonneg (mul_nonneg (p.kernel.pos t).le (H _)),Pi.add_apply,←mul_add]
    apply mul_le_mul_of_nonneg_left _ (p.kernel.pos t).le
    linarith [(abs_le.mp (E (s+t))).1]

theorem geometric (n : ℕ) (s : ℝ) :
    dist (smooth k N n s) (smooth k N (n+1) s) ≤ 1/2 * (3/10)^n := by
  rw [Real.dist_eq]
  induction n generalizing s with
  | zero => simpa [smooth] using p.error s
  | succ n ih =>
    rw [pow_succ,←mul_assoc]
    exact p.kernel.contract ih ((p.estimate n).2.2.2 s) ((p.estimate (n+1)).2.2.2 s)

theorem converge (s : ℝ) :
    ∃ x, Tendsto (fun n => smooth k N n s) atTop (𝓝 x) :=
  cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (r := 3/10) (C := 1/2) (by norm_num) (fun n => p.geometric n s))

end Staircase
end KiwiLean.R406
