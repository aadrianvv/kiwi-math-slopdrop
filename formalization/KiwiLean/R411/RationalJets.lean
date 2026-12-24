import KiwiLean.R411.RootSamples

/-! # Exact evaluation of three consecutive Chebyshev derivatives

Solve the differentiated differential equation in descending order,
starting at the constant top derivative.
-/

namespace KiwiLean.R411.RationalJets
open Set Polynomial Polynomial.Chebyshev
open Spline (D sigma)
variable {n k m : ℕ}

def d (n k : ℕ) : ℚ := (n:ℚ) / (n+k : ℚ) *
    ((n+k).factorial * (2:ℚ)^k * k.factorial / ((n-k).factorial * ((2*k).factorial:ℚ)))

theorem d_cast (n k : ℕ) : (d n k : ℝ) = D n k := by simp [d,D]

def values (n : ℕ) (y : ℚ) : ℕ → ℚ × ℚ × ℚ
  | 0 => (2^(n-1) * n.factorial,0,0)
  | m+1 =>
    let k := ((n-(m+1):ℕ):ℚ)
    let e := values n y m
    (((2*k+1)*y*e.1 - (1-y^2)*e.2.1)/((n:ℚ)^2-k^2), e.1, e.2.1)

theorem values_cast (hn : 0 < n) (hk : k+m = n) (y : ℚ) :
    ((values n y m).1 : ℝ) = (derivative^[k] (T ℝ n)).eval (y:ℝ) ∧
    ((values n y m).2.1 : ℝ) = (derivative^[k+1] (T ℝ n)).eval (y:ℝ) ∧
    ((values n y m).2.2 : ℝ) = (derivative^[k+2] (T ℝ n)).eval (y:ℝ) := by
  induction m generalizing k with
  | zero =>
    rw [Nat.add_zero] at hk
    subst k
    have hd := natDegree_iterate_derivative (T ℝ n) n
    rw [natDegree_T,Int.natAbs_natCast,Nat.sub_self] at hd
    rw [Alternation.top hn, Function.iterate_succ_apply' (derivative (R := ℝ)) (n+1),
      Function.iterate_succ_apply' (derivative (R := ℝ)) n,
      eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hd)]
    simp [values,sigma]
  | succ m ih =>
    obtain ⟨h0,h1,_⟩ := ih (k := k+1) (by omega)
    rw [values,show n-(m+1)=k by omega]
    refine ⟨?_,h0,h1⟩
    have ha : (k:ℝ) < n := by exact_mod_cast (show k < n by omega)
    have hp : (k:ℝ)^2 < (n:ℝ)^2 := by gcongr
    have he := one_sub_X_sq_mul_iterate_derivative_T_eval (R := ℝ) n k y
    push_cast at he ⊢
    rw [h0,h1,div_eq_iff (sub_pos.mpr hp).ne']
    linarith only [he]

#print axioms values_cast
end KiwiLean.R411.RationalJets
