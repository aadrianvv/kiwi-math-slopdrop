import KiwiLean.R411.PolynomialBarrier

/-! # Iterating the logarithmic derivative bound

After k steps every root is strictly past the midpoint of the
comparison interval. A product estimate then controls the absolute
value on the entire interval, even after a change of sign.
-/
noncomputable section
namespace KiwiLean.R411.Collar
open Polynomial Finset

variable {p : ℝ[X]} {x h d : ℝ} {k : ℕ}

theorem barrier_step (hs : p.Splits) (hd : 0 < p.natDegree) (hx : ∀ i, x < root p i)
    (hh : 0 < h) (hl : h * phi p x < 1) :
    (∀ i, x+h < root p.derivative i) ∧ h * phi p.derivative (x+h) < 1 := by
  have hp : p ≠ 0 := by intro he; simp [he] at hd
  have hy := advance hx hh hl
  have hn (t : ℝ) (ht : t ≤ x+h) : p.derivative.eval t ≠ 0 := by
    have hu := fun i => ht.trans_lt (hy i)
    have hv := left_nonzero hp hs hu
    rw [logderiv hs hv]
    exact neg_ne_zero.mpr (mul_ne_zero hv (phi_pos hs hd hu).ne')
  have hz := hn (x+h) le_rfl
  constructor
  · intro i
    apply lt_of_not_ge
    intro hi
    have hg : p.derivative ≠ 0 := by intro he; simp [he] at hz
    exact hn _ hi (root_eval hg i)
  have he := second_identity hp hs hy
  have hv := left_nonzero hp hs hy
  rw [logderiv (split_derivative hs) hz,logderiv hs hv] at he
  have hir : phi p (x+h) * phi p.derivative (x+h) =
      (phi p (x+h))^2 - second p (x+h) := by
    apply mul_left_cancel₀ hv
    linarith only [he]
  apply lt_of_mul_lt_mul_left _ (phi_pos hs hd hy).le
  rw [mul_one,mul_left_comm,hir]
  linarith only [square_bound hs hd hx hh hl]

theorem barrier_iterate (hp : p ≠ 0) (hs : p.Splits) (hx : ∀ i, x < root p i)
    (hh : 0 < h) (hl : h * phi p x < 1) (hk : k ≤ p.natDegree) :
    derivative^[k] p ≠ 0 ∧ (derivative^[k] p).Splits ∧
      ∀ i, x+k*h < root (derivative^[k] p) i := by
  induction k generalizing p x with
  | zero => simp only [Function.iterate_zero_apply,Nat.cast_zero,zero_mul,add_zero]; exact ⟨hp,hs,hx⟩
  | succ k ih =>
    have hd : 0 < p.natDegree := by omega
    obtain ⟨hb,hb'⟩ := barrier_step hs hd hx hh hl
    have hn : p.derivative ≠ 0 := by
      have hv := left_nonzero hp hs hx
      intro he
      have hu := logderiv hs hv
      rw [he,eval_zero] at hu
      exact (neg_ne_zero.mpr (mul_ne_zero hv (phi_pos hs hd hx).ne')) hu.symm
    rw [Function.iterate_succ_apply,Nat.cast_succ,show x+((k:ℝ)+1)*h = x+h+k*h by ring]
    exact ih hn (split_derivative hs) hb hb' (by rw [natDegree_derivative]; omega)

theorem midpoint (hs : p.Splits) (hd : 0 ≤ d) (hr : ∀ i, d/2 < root p i) :
    |p.eval d| ≤ |p.eval 0| := by
  rw [hs.eval_eq_prod_roots d,hs.eval_eq_prod_roots 0,roots_prod,roots_prod,
    abs_mul,abs_mul,Finset.abs_prod,Finset.abs_prod]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) ?_
  intro i _
  rw [zero_sub,abs_neg,abs_of_pos (by linarith [hr i] : 0 < root p i)]
  exact abs_le.mpr ⟨by linarith,by linarith [hr i]⟩

theorem derivative_comparison (hs : p.Splits) (hx : ∀ i, x < root p i) (hd : 0 ≤ d)
    (hu : x < d/2) (hk : 0 < k) (hl : (d/2-x)*phi p x < k) :
    |(derivative^[k] p).eval d| ≤ |(derivative^[k] p).eval 0| := by
  by_cases hk' : k ≤ p.natDegree
  · have hp : p ≠ 0 := by intro he; simp [he] at hk'; omega
    let h := (d/2-x)/k
    have hh : 0 < h := div_pos (sub_pos.mpr hu) (by positivity)
    have hl' : h*phi p x < 1 := by
      rw [show h = (d/2-x)/k from rfl,div_mul_eq_mul_div,div_lt_one (by positivity)]
      exact hl
    obtain ⟨_,hs',hr⟩ := barrier_iterate hp hs hx hh hl' hk'
    rw [show x+k*h = d/2 by unfold h; rw [mul_div_cancel₀ _ (by positivity : (k:ℝ) ≠ 0)]; ring] at hr
    exact midpoint hs' hd hr
  rw [iterate_derivative_eq_zero (lt_of_not_ge hk')]
  simp

#print axioms derivative_comparison
end KiwiLean.R411.Collar
