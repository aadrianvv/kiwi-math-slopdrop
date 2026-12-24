import KiwiLean.R411.NodeFactorization
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-! # Ordered simple roots of each Chebyshev derivative -/
noncomputable section
namespace KiwiLean.R411.Central
open Polynomial Polynomial.Chebyshev Real Set

private theorem ordered_T (n : ℕ) :
    ∃ x : Fin n → ℝ, OrderedRoots (T ℝ n) x := by
  let a := fun i : Fin n => ((i:ℝ)*π+π/2)/n
  have ha (i : Fin n) : a i ∈ Ioo 0 π := by
    have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
    refine ⟨by unfold a; positivity,?_⟩
    unfold a
    rw [div_lt_iff₀ (by positivity)]
    have hi : (i:ℝ)+1 ≤ n := by exact_mod_cast i.isLt
    linarith only [mul_le_mul_of_nonneg_right hi pi_pos.le,pi_pos]
  refine ⟨fun i => Real.cos (a i),?_,?_,?_⟩
  · intro i j hij
    apply Real.strictAntiOn_cos (Ioo_subset_Icc_self (ha i)) (Ioo_subset_Icc_self (ha j))
    have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
    unfold a
    gcongr
    exact_mod_cast (show i.val < j.val from hij)
  · intro i
    have h1 := Real.strictAntiOn_cos (Ioo_subset_Icc_self (ha i))
      (right_mem_Icc.mpr pi_pos.le) (ha i).2
    have h2 := Real.strictAntiOn_cos (left_mem_Icc.mpr pi_pos.le)
      (Ioo_subset_Icc_self (ha i)) (ha i).1
    rw [Real.cos_pi] at h1
    rw [Real.cos_zero] at h2
    exact ⟨h1,h2⟩
  · intro i
    have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
    rw [T_real_cos,Int.cast_natCast]
    unfold a
    rw [mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0),Real.cos_add_pi_div_two,
      Real.sin_nat_mul_pi,neg_zero]

theorem ordered_derivatives (n j m : ℕ) (hm : j+m=n) :
    ∃ x : Fin m → ℝ, OrderedRoots (derivative^[j] (T ℝ n)) x := by
  induction j generalizing m with
  | zero =>
    rw [zero_add] at hm
    subst m
    exact ordered_T n
  | succ j ih =>
    obtain ⟨u,hu⟩ := ih (m+1) (by omega)
    rw [Function.iterate_succ_apply']
    exact hu.derivative

private theorem polynomial_symmetry (n j : ℕ) :
    ∃ c : ℝ, ∀ t, (derivative^[j] (T ℝ n)).eval (-t) =
      c * (derivative^[j] (T ℝ n)).eval t := by
  induction j with
  | zero =>
    exact ⟨_,fun t => T_eval_neg (R := ℝ) n t⟩
  | succ j ih =>
    obtain ⟨c,hc⟩ := ih
    let p := derivative^[j] (T ℝ n)
    rw [Function.iterate_succ_apply']
    refine ⟨-c,fun t => ?_⟩
    have hh := (p.hasDerivAt (-t)).comp t (hasDerivAt_id' t).neg
    change HasDerivAt (fun x => p.eval (-x)) (p.derivative.eval (-t) * (-1)) t at hh
    rw [show (fun x => p.eval (-x)) = (fun x => c*p.eval x) from funext hc] at hh
    have he := hh.unique ((p.hasDerivAt t).const_mul c)
    change p.derivative.eval (-t) = -c * p.derivative.eval t
    linarith only [he]

theorem derivative_root_symmetry (n j : ℕ) (t : ℝ)
    (ht : (derivative^[j] (T ℝ n)).eval t = 0) :
    (derivative^[j] (T ℝ n)).eval (-t) = 0 := by
  obtain ⟨c,hc⟩ := polynomial_symmetry n j
  rw [hc,ht,mul_zero]

#print axioms ordered_derivatives
#print axioms derivative_root_symmetry
end KiwiLean.R411.Central
