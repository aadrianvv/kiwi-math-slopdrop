import KiwiLean.R033.PhysicalResampledDriftMass
import KiwiLean.R033.ReverseAbelWord
/-! Remove both old centered end words from a genuine positive-drift
bound. Their contribution is controlled by one prefix maximum per end. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set Finset Real

theorem reflected_centered_cap {n H:ℕ}(cut:2*H≤n)(u:ℕ→ℝ){x:ℝ}(x0:0≤x)(x1:x≤1):
    |∑j∈range H,u j*x^(n-j)|≤2*runAbs u H:=by
  by_cases h:H=0
  · subst H; simp [runAbs]
  have F:(∑j∈range H,u j*x^(n-j))=
      x^(n+1-H)*(kac H (fun j=>u (H-1-j))).eval x:=by
    rw [kac_eval,Finset.mul_sum,←Finset.sum_range_reflect (fun j=>u j*x^(n-j)) H]
    apply sum_congr rfl
    intro j hj
    have jh:=mem_range.mp hj
    rw [←mul_assoc,mul_comm (x^(n+1-H)) (u (H-1-j)),mul_assoc,←pow_add]
    congr 2
    omega
  rw [F,abs_mul,abs_of_nonneg (pow_nonneg x0 _)]
  have C:=finite_abel_cap (fun j=>u (H-1-j)) H
    (mul_nonneg (by norm_num) (runAbs_nonneg ..)) x0 x1
    (fun m hm=>reverse_prefix_cap u hm)
  calc _≤1*(2*runAbs u H):=mul_le_mul (pow_le_one₀ x0 x1) C (abs_nonneg _) (by norm_num)
       _=_:=one_mul _

theorem subtract_centered_end_caps {n H:ℕ}(cut:2*H≤n)(u:ℕ→ℝ){x:ℝ}(x0:0≤x)(x1:x≤1):
    |(kac H u).eval x|+|∑j∈range H,u (n-j)*x^(n-j)|≤
      runAbs u H+2*runAbs (fun j=>u (n-j)) H:=by
  exact add_le_add (finite_abel_cap u H (runAbs_nonneg ..) x0 x1
    (fun m hm=>pref_le_runAbs u hm)) (reflected_centered_cap cut _ x0 x1)

theorem fresh_positive_after_auxiliary_drift {S C O T F b c:ℝ}
    (_b0:0<b)(cb:2*b≤c)(s0:0<S)(aux:0<C+b*S)
    (cap:|O|+|T|≤b*S)(fresh:c*S≤F):
    0<F+C-O-T:=by
  nlinarith only [aux,cap,abs_nonneg O,abs_nonneg T,le_abs_self O,le_abs_self T,fresh,
     mul_le_mul_of_nonneg_right cb s0.le]

#print axioms subtract_centered_end_caps
#print axioms fresh_positive_after_auxiliary_drift
end KiwiLean.R033
