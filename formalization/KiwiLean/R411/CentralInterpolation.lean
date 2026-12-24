import KiwiLean.R411.NodeProducts

/-! # The central interpolation estimate (12)

Use the polynomial differential equation to estimate the sum of squares
of the deleted products. A weighted Cauchy inequality then controls the
interpolation coefficients in (7).
-/

noncomputable section
namespace KiwiLean.R411.Central
open Real Finset

variable {m : ℕ} {z : Fin m → ℝ} {K B β A t c d r δ Y : ℝ}

def P (z : Fin m → ℝ) (A B t : ℝ) :=
  Q z t ^ 2 + width B t / A * deriv (Q z) t ^ 2

def Equation (z : Fin m → ℝ) (K B A t : ℝ) :=
  width B t * deriv (deriv (Q z)) t + (2*K+3)*coord B t*deriv (Q z) t + A*Q z t = 0

def Interpolates (z : Fin m → ℝ) (K B r t Y : ℝ) : Prop :=
  ∃ (a w : ℝ) (v : Fin m → ℝ), |a| ≤ 1 ∧ |w| ≤ 1 ∧ (∀ i, |v i| ≤ 1) ∧
    Y = a*Q z t - t*(∑ i, nodeWeight z K B i * v i * deleted z i t) - t/r*Q z t*w

theorem P_ge_sq (z : Fin m → ℝ) (ha : 0 < A) (hl : 0 ≤ width B t) :
    Q z t ^ 2 ≤ P z A B t := by unfold P; exact le_add_of_nonneg_right (by positivity)

theorem P_nonneg (z : Fin m → ℝ) (ha : 0 < A) (hl : 0 ≤ width B t) :
    0 ≤ P z A B t := (sq_nonneg _).trans (P_ge_sq z ha hl)

theorem squares_eq (hk : 0 ≤ K) (ha : 0 < A) (hz : ∀ i, 0 < z i)
    (he : Equation z K B A t) :
    (∑ i, nodeWeight z K B i * deleted z i t ^ 2) =
      A/(2*K+1)*P z A B t + coord B t*Q z t*deriv (Q z) t -
        m*(Q z t^2/B)/(2*K+1) := by
  apply (mul_left_cancel₀ (show 2*K+1 ≠ 0 by positivity))
  rw [weighted_squares z hk hz, mul_sub (2*K+1),mul_add (2*K+1),← mul_assoc (2*K+1),mul_div_cancel₀ _ (by positivity),
    mul_div_cancel₀ _ (by positivity)]
  unfold Equation at he
  rw [P,mul_add,← mul_assoc A,mul_div_cancel₀ _ ha.ne']
  linear_combination -(Q z t) * he

private theorem product_aux {q p a u : ℝ} (ha : 0 < a) (hu : 0 < u) :
    |q*p| ≤ 1/2*√(a/u)*(q^2+u/a*p^2) := by
  apply le_of_pow_le_pow_left₀ (show (2:ℕ) ≠ 0 by decide) (by positivity)
  rw [sq_abs,mul_pow (1/2*√(a/u)), mul_pow (1/2:ℝ),Real.sq_sqrt (by positivity)]
  field_simp
  nlinarith [sq_nonneg (a*q^2-u*p^2)]

theorem squares_upper (hk : 0 ≤ K) (hb : 0 < B) (ha : 0 < (2*K+3)*β)
    (hz : ∀ i, 0 < z i) (he : Equation z K B ((2*K+3)*β) t)
    (hx : |coord B t| ≤ 1) (hc : 0 < c*(2-d)) (hl : c*(2-d) ≤ width B t) :
    (∑ i, nodeWeight z K B i * deleted z i t ^ 2) ≤
      factor K β c d * P z ((2*K+3)*β) B t := by
  let A := (2*K+3)*β
  have hw := hc.trans_le hl
  have hp := P_nonneg z ha hw.le
  rw [squares_eq hk ha hz he, factor,add_mul _ _ (P z _ _ _)]
  refine le_trans (sub_le_self _ (by positivity)) (add_le_add le_rfl ?_)
  rw [mul_assoc]
  refine le_trans (le_abs_self _) ?_
  rw [abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) hx).trans ?_
  refine (product_aux ha hw).trans ?_
  change 1/2*√(A/width B t)*P z A B t ≤ _
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (div_le_div_of_nonneg_left ha.le hc hl)) (by norm_num)) hp

private theorem weighted_sum {a v q : Fin m → ℝ} (ha : ∀ i, 0 ≤ a i) (hv : ∀ i, |v i| ≤ 1) :
    |∑ i, a i*v i*q i| ≤ √(∑ i, a i) * √(∑ i, a i*q i^2) := by
  refine le_trans (abs_sum_le_sum_abs _ _) ?_
  have h := Real.sum_mul_le_sqrt_mul_sqrt univ (fun i => √(a i)) (fun i => √(a i) * |q i|)
  simp only [mul_pow,Real.sq_sqrt (ha _),sq_abs,← mul_assoc,← sq] at h
  refine le_trans ?_ h
  apply sum_le_sum
  intro i _
  rw [abs_mul,abs_mul,abs_of_nonneg (ha i)]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (ha i) (hv i)) (abs_nonneg _)

theorem interpolation_estimate {F : ℝ} (hr : 0 < r) (ht : 0 ≤ t)
    (hi : Interpolates z K B r t Y) (ha : 0 < A) (hl : 0 ≤ width B t)
    (hd : ∀ i, 0 ≤ nodeWeight z K B i)
    (he : (∑ i, nodeWeight z K B i) = δ)
    (hf : (∑ i, nodeWeight z K B i * deleted z i t ^2) ≤ F*P z A B t) :
    |Y| ≤ (1+(1/r+√(δ*F))*t)*√(P z A B t) := by
  obtain ⟨a,w,v,ha',hw,hv,rfl⟩ := hi
  have hp := P_nonneg z ha hl
  have hδ : 0 ≤ δ := he ▸ sum_nonneg (fun i _ => hd i)
  have hq : |Q z t| ≤ √(P z A B t) := Real.le_sqrt_of_sq_le
    (by rw [sq_abs]; exact P_ge_sq z ha hl)
  have hs : |∑ i, nodeWeight z K B i*v i*deleted z i t| ≤ √(δ*F) * √(P z A B t) := by
    refine le_trans (weighted_sum (q := fun i => deleted z i t) hd hv) ?_
    rw [he, ← Real.sqrt_mul hδ, ← Real.sqrt_mul' _ hp, mul_assoc]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hf hδ)
  refine le_trans (abs_sub _ _) (le_trans (add_le_add (abs_sub _ _) le_rfl) ?_)
  rw [abs_mul,abs_mul t,abs_of_nonneg ht,abs_mul,abs_mul,abs_of_nonneg (div_nonneg ht hr.le)]
  calc
    _ ≤ 1*√(P z A B t)+t*(√(δ*F)*√(P z A B t))+(t/r*√(P z A B t))*1 :=
      add_le_add (add_le_add (mul_le_mul ha' hq (abs_nonneg _) zero_le_one)
        (mul_le_mul_of_nonneg_left hs ht)) (mul_le_mul
          (mul_le_mul_of_nonneg_left hq (by positivity)) hw (by positivity) (by positivity))
    _ = _ := by ring

#print axioms squares_upper
#print axioms interpolation_estimate

end KiwiLean.R411.Central
