import KiwiLean.R411.NodalPerturbation

/-! # Alternation at the Chebyshev extrema

The perturbation by c Tₙ′ preserves all the interior extremal values and
can weaken the alternation at only one endpoint.
-/
noncomputable section
namespace KiwiLean.R411.Alternation
open Set Polynomial Polynomial.Chebyshev Real

variable {n i m j : ℕ} {c r : ℝ} {g : ℝ → ℝ}

def angle (n i : ℕ) : ℝ := i * π / n
def node (n i : ℕ) : ℝ := -Real.cos (angle n i)

theorem node_mem (n i : ℕ) : node n i ∈ Icc (-1:ℝ) 1 := by
  have hh := Real.cos_mem_Icc (angle n i)
  unfold node
  exact ⟨neg_le_neg hh.2,by linarith [hh.1]⟩

theorem angle_mem (hn : 0 < n) (hi : i ≤ n) : angle n i ∈ Icc 0 π := by
  unfold angle
  refine ⟨by positivity,?_⟩
  rw [div_le_iff₀ (by positivity),mul_comm π]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi) pi_pos.le

theorem node_step (hi : i < n) : node n i < node n (i+1) := by
  have hn : 0 < n := by omega
  apply neg_lt_neg
  refine strictAntiOn_cos (angle_mem hn hi.le) (angle_mem hn hi) ?_
  unfold angle
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by exact_mod_cast (Nat.lt_succ_self i))
    pi_pos) (by positivity)

theorem node_value (hn : 0 < n) (i : ℕ) :
    (T ℝ n).eval (node n i) = (-1:ℝ)^n * (-1:ℝ)^i := by
  rw [node,T_eval_neg,Int.cast_negOnePow_natCast,T_real_cos,Int.cast_natCast,angle,
    mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0),Real.cos_nat_mul_pi]

theorem derivative_reflect (n : ℕ) (x : ℝ) :
    (derivative (T ℝ n)).eval (-x) = -((-1:ℝ)^n) * (derivative (T ℝ n)).eval x := by
  let p := T ℝ n
  have hh := (p.hasDerivAt (-x)).comp x (hasDerivAt_id' x).neg
  change HasDerivAt (fun y => p.eval (-y)) (p.derivative.eval (-x) * (-1)) x at hh
  have he : (fun y => p.eval (-y)) = (fun y => (-1:ℝ)^n * p.eval y) := by
    funext y
    rw [show p.eval (-y) = _ from T_eval_neg (R := ℝ) n y,Int.cast_negOnePow_natCast]
  rw [he] at hh
  have hd := hh.unique ((p.hasDerivAt x).const_mul ((-1:ℝ)^n))
  change p.derivative.eval (-x) = -((-1:ℝ)^n) * p.derivative.eval x
  linarith only [hd]

theorem node_derivative (hi : 0 < i) (hi' : i < n) :
    (derivative (T ℝ n)).eval (node n i) = 0 := by
  have hn : 0 < n := by omega
  have hs : 0 < Real.sin (angle n i) := by
    apply Real.sin_pos_of_pos_of_lt_pi (by unfold angle; positivity)
    rw [angle,div_lt_iff₀ (by positivity),mul_comm π]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast hi') pi_pos
  let a := angle n i
  have hd := ((T ℝ n).hasDerivAt (Real.cos a)).comp a (Real.hasDerivAt_cos a)
  change HasDerivAt (fun x => (T ℝ n).eval (Real.cos x))
    ((derivative (T ℝ n)).eval (Real.cos a) * -Real.sin a) a at hd
  have he : (fun x => (T ℝ n).eval (Real.cos x)) = (fun x => Real.cos (n*x)) := by
    funext x
    rw [T_real_cos,Int.cast_natCast]
  rw [he] at hd
  have hh := hd.unique ((hasDerivAt_id' a).const_mul (n:ℝ)).cos
  rw [show (n:ℝ)*a = i*π from mul_div_cancel₀ _ (by positivity),Real.sin_nat_mul_pi,
    neg_zero,zero_mul] at hh
  rw [node,derivative_reflect,(mul_eq_zero.mp hh).resolve_right (neg_ne_zero.mpr hs.ne'),mul_zero]

theorem correction_sign (hn : 0 < n) (hi : i ≤ n)
    (hl : i = 0 → c ≤ 0) (hr : i = n → 0 ≤ c) :
    0 ≤ (T ℝ n).eval (node n i) * (c * (derivative (T ℝ n)).eval (node n i)) := by
  by_cases h : i = 0
  · subst i
    have hc := hl rfl
    rw [show node n 0 = -1 by simp [node,angle],T_eval_neg_one,Int.cast_negOnePow_natCast,
      derivative_reflect,derivative_T_eval_one]
    rcases neg_one_pow_eq_or ℝ n with h|h <;> rw [h] <;> nlinarith [mul_nonpos_of_nonpos_of_nonneg
      hc (sq_nonneg ((n:ℤ):ℝ))]
  by_cases h' : i = n
  · subst i
    have hc := hr rfl
    have he : angle n n = π := by unfold angle; field_simp
    rw [node,he,Real.cos_pi,neg_neg,T_eval_one,derivative_T_eval_one]
    positivity
  rw [node_derivative (by omega) (by omega),mul_zero,mul_zero]

theorem alternating_range (hn : 0 < n) (hg : IntervalAdmissible n (-1) 1 g) (hr : |r| < 1)
    (hu : j+m ≤ n+1) (hl : j = 0 → c ≤ 0) (hr' : j+m = n+1 → 0 ≤ c) :
    Samples (perturb n g r c) m := by
  refine ⟨(-1:ℝ)^n * (-1:ℝ)^j,fun i => node n (j+i),fun i _ => node_mem _ _,?_,?_⟩
  · intro i hi
    exact node_step (i := j+i) (by omega)
  intro i hi
  have hs := correction_sign (c := c) hn (show j+i ≤ n by omega)
    (fun h => hl (by omega)) (fun h => hr' (by omega))
  have he := node_value hn (j+i)
  rw [pow_add,← mul_assoc] at he
  rw [← he]
  let x := node n (j+i)
  let t := (T ℝ n).eval x
  have ht : |t| = 1 := by
    unfold t x
    rw [node_value hn,abs_mul,abs_pow,abs_pow,abs_neg,abs_one,one_pow,one_pow,one_mul]
  have ht' : t*t = 1 := by rw [←sq,←sq_abs,ht,one_pow]
  have hb : t * (r * g x) < 1 := by
    apply lt_of_le_of_lt (le_abs_self _)
    rw [abs_mul,ht,one_mul,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hg.2.1 _ (node_mem _ _))).trans_lt hr
  change 0 < t * (t + c * (derivative (T ℝ n)).eval x - r * g x)
  change 0 ≤ t * (c * (derivative (T ℝ n)).eval x) at hs
  rw [mul_sub,mul_add,ht']
  linarith

theorem alternating (hn : 0 < n) (hg : IntervalAdmissible n (-1) 1 g) (hr : |r| < 1)
    (c : ℝ) : Samples (perturb n g r c) n := by
  rcases le_total c 0 with h|h
  · exact alternating_range (j := 0) hn hg hr (by omega) (fun _ => h) (by omega)
  · exact alternating_range (j := 1) hn hg hr (by omega) (by omega) (fun _ => h)

theorem alternating_zero (hn : 0 < n) (hg : IntervalAdmissible n (-1) 1 g) (hr : |r| < 1) :
    Samples (perturb n g r 0) (n+1) :=
  alternating_range (j := 0) hn hg hr (by omega) (fun _ => le_rfl) (fun _ => le_rfl)

#print axioms alternating_zero
#print axioms alternating
end KiwiLean.R411.Alternation
