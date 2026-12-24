import KiwiLean.R411.IntervalDilation

/-! # A comparison polynomial for stationary first derivatives

The polynomial Tₙ+cTₙ' preserves the first n alternating values in sign
and magnitude when c is nonpositive. An affine substitution aligns its
last retained extremum with the candidate point.
-/
noncomputable section
namespace KiwiLean.R411.Alternation
open Set Polynomial Polynomial.Chebyshev
open Spline (sigma eval_iterated_deriv)

variable {n k : ℕ} {a b c s r x : ℝ} {F : ℝ → ℝ}

def shifted (n : ℕ) (s c : ℝ) :=
  rescale (s-1) s (perturb n 0 0 c)

def difference (n : ℕ) (s c r : ℝ) (F : ℝ → ℝ) :=
  shifted n s c - fun y => r * F y

private theorem zero_test (n : ℕ) : IntervalAdmissible n (-1) 1 0 := by
  refine ⟨contDiff_const,by simp,?_⟩
  intro t _ u _
  have hz : iteratedDeriv (n-1) (0 : ℝ → ℝ) = 0 := by funext x; simp
  rw [hz,Pi.zero_apply,Pi.zero_apply,sub_zero,abs_zero]
  unfold sigma
  positivity

theorem smooth_shifted (n : ℕ) (s c : ℝ) :
    ContDiff ℝ (n-1:ℕ) (shifted n s c) :=
  (smooth_perturb (zero_test n) 0 c).comp (contDiff_const.add (contDiff_const.mul contDiff_id))

theorem smooth_difference (hf : IntervalAdmissible n (-1) 1 F) (s c r : ℝ) :
    ContDiff ℝ (n-1:ℕ) (difference n s c r F) :=
  (smooth_shifted n s c).sub (contDiff_const.mul hf.1)

theorem shifted_jet (hk : k < n) (s c x : ℝ) :
    iteratedDeriv k (shifted n s c) x = s^k *
      ((derivative^[k] (T ℝ n)).eval (s-1+s*x) +
        c*(derivative^[k+1] (T ℝ n)).eval (s-1+s*x)) := by
  rw [shifted,rescale_jet (smooth_perturb (zero_test n) 0 c) hk,jet (zero_test n) hk,
    zero_mul,sub_zero]

theorem difference_jet (hf : IntervalAdmissible n (-1) 1 F) (hk : k < n) (s c r x : ℝ) :
    iteratedDeriv k (difference n s c r F) x =
      iteratedDeriv k (shifted n s c) x - r * iteratedDeriv k F x := by
  have h₁ : ContDiff ℝ k (shifted n s c) :=
    (smooth_shifted n s c).of_le (by exact_mod_cast (show k ≤ n-1 by omega))
  have h₂ : ContDiff ℝ k (fun y => r*F y) :=
    contDiff_const.mul (hf.1.of_le (by exact_mod_cast (show k ≤ n-1 by omega)))
  rw [difference,iteratedDeriv_sub h₁.contDiffAt h₂.contDiffAt,iteratedDeriv_const_mul_field]

theorem difference_top (hn : 0 < n) (hf : IntervalAdmissible n (-1) 1 F)
    (hs : 0 < s) (hr : |r| ≤ s^n) (c : ℝ) :
    MonotoneOn (iteratedDeriv (n-1) (difference n s c r F)) (Icc (-1) 1) := by
  intro a ha b hb hab
  rcases hab.eq_or_lt with he|h
  · exact he ▸ le_rfl
  have hh := hf.2.2 b hb a ha
  rw [abs_of_pos (sub_pos.mpr h)] at hh
  have he := le_trans (le_abs_self (r * (iteratedDeriv (n-1) F b - iteratedDeriv (n-1) F a)))
    ((abs_mul _ _).le.trans (mul_le_mul hr hh (abs_nonneg _) (by positivity)))
  have ht := top_slope hn (show s-1+s*a < s-1+s*b by nlinarith)
  rw [difference_jet hf (by omega),difference_jet hf (by omega),shifted_jet (by omega),
    shifted_jet (by omega),Nat.sub_add_cancel hn,top hn,top hn]
  rw [show s^n = s^(n-1)*s by rw [←pow_succ,Nat.sub_add_cancel hn]] at he
  linarith only [he,congrArg (s^(n-1)*·) ht]

theorem difference_samples (hn : 0 < n) (hf : IntervalAdmissible n (-1) 1 F)
    (hs : 0 < s) (hr : |r| < 1) (hc : c ≤ 0) (hx : x ≤ 1) (he : s-1+s*x = node n (n-1)) :
    Samples (difference n s c r F) n := by
  let y := fun j => (node n j + 1)/s - 1
  have hmem (j : ℕ) (hj : j < n) : y j ∈ Icc (-1:ℝ) 1 := by
    have hu : node n j ≤ node n (n-1) := by
      exact neg_le_neg (Real.strictAntiOn_cos.antitoneOn (angle_mem hn hj.le)
        (angle_mem hn (Nat.sub_le n 1)) (by unfold angle; gcongr; omega))
    unfold y
    rw [mem_Icc,le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ hs,div_le_iff₀ hs]
    exact ⟨by linarith [(node_mem n j).1], by nlinarith⟩
  refine ⟨(-1:ℝ)^n,y,hmem,?_,?_⟩
  · intro j hj
    unfold y
    gcongr
    exact node_step (by omega)
  intro j hj
  have hy : s-1+s*y j = node n j := by unfold y; field_simp; ring
  have hs' := correction_sign (c := c) hn hj.le (fun _ => hc) (by omega)
  rw [←node_value hn j]
  have ht : |(T ℝ n).eval (node n j)| = 1 := by simp [node_value hn,abs_mul]
  have ht' : (T ℝ n).eval (node n j)*(T ℝ n).eval (node n j) = 1 := by
    rw [←sq,←sq_abs,ht,one_pow]
  have hb : (T ℝ n).eval (node n j) * (r*F (y j)) < 1 := by
    apply lt_of_le_of_lt (le_abs_self _)
    rw [abs_mul,ht,one_mul,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hf.2.1 _ (hmem j hj))).trans_lt hr
  simp only [difference,shifted,rescale,perturb,Pi.sub_apply,Pi.add_apply,hy,zero_mul,sub_zero]
  linarith only [ht',hs',hb]

#print axioms difference_top
#print axioms difference_samples
end KiwiLean.R411.Alternation
