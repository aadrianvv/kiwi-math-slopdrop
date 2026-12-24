import KiwiLean.R411.NodalAgreements
import KiwiLean.R411.LargeSigma

/-! # Exact top coefficient of the interpolation remainder -/
namespace KiwiLean.R411.Central
open Polynomial Finset NearLarge
open Spline (D D_eval D_step sigma)

theorem tailScale_deriv {m : ℕ} (z : Fin m → ℝ) :
    tailScale z ((m:ℝ)+1) = |iteratedDeriv m (Q z) 0| := by
  let p := productPoly z univ
  have he : Q z = fun t => p.eval t := funext fun t => (productPoly_eval z univ t).symm
  have h0 : iteratedDeriv m (Q z) 0 = (m.factorial:ℝ) * p.coeff m := by
    rw [he,Spline.eval_iterated_deriv]
    dsimp only
    rw [← coeff_zero_eq_eval_zero,coeff_iterate_derivative,
      zero_add,Nat.descFactorial_self,nsmul_eq_mul]
  rw [h0,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),tailScale,tailPoly,coeff_C_mul,
    coeff_X_mul,abs_mul,abs_neg,abs_of_pos (by positivity : 0 < 1 / ((m:ℝ)+1)),
    Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  unfold p
  field_simp

theorem normalizedQ_iterated (n k j : ℕ) :
    iteratedDeriv j (normalizedQ n k) = fun t =>
      chebJet n k (k+1+j) t * (-(1/scale n k))^j / D n (k+1) := by
  induction j with
  | zero => simp; rfl
  | succ j ih =>
    rw [iteratedDeriv_succ,ih]
    funext t
    have hh := (((chebJet_deriv n k (k+1+j) t).mul_const
      ((-(1/scale n k))^j)).div_const (D n (k+1))).deriv
    rw [hh,pow_succ]
    ring

theorem tailScale_grid {n k : ℕ} {z : Fin (n-k-1) → ℝ} (hk : k < n)
    (hq : Q z = normalizedQ n k) :
    tailScale z ((n-k:ℕ):ℝ) = sigma n / (D n k * scale n k ^ (n-k)) := by
  have hn : 0 < n := by omega
  have hb := scale_pos hk
  have hd : 0 < D n k := by unfold D; positivity
  have hd' : D n (k+1) = scale n k * D n k := by
    rw [NearLarge.scale,div_mul_eq_mul_div,eq_div_iff (by positivity),mul_comm]
    exact D_step hk
  have he : chebJet n k n 0 = sigma n := by
    rw [chebJet,coord,zero_div,sub_zero,D_eval hn le_rfl,D_self_sigma hn]
  have hm : ((n-k:ℕ):ℝ) = ((n-k-1:ℕ):ℝ)+1 := by
    exact_mod_cast (show n-k = n-k-1+1 by omega)
  rw [hm,tailScale_deriv,hq,normalizedQ_iterated,show k+1+(n-k-1) = n by omega]
  dsimp only
  rw [
    he,hd',abs_div,abs_mul,abs_pow,abs_neg,abs_of_pos (by unfold sigma; positivity : 0 < sigma n),
    abs_of_pos (by positivity : 0 < 1/scale n k),
    abs_of_pos (by positivity : 0 < scale n k * D n k),div_pow,one_pow]
  conv => rhs; rw [show n-k = n-k-1+1 by omega,pow_succ]
  field_simp

#print axioms tailScale_grid
end KiwiLean.R411.Central
