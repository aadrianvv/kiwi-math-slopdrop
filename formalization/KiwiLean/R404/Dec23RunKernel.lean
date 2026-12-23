import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic
/-! Multiplicative costs of arbitrary ordered runs separated by deleted
annuli. A fixed number of six-arm interruptions preserves any slightly
smaller exponent, and adding the possible initial four-arm run causes
no loss at all in the four-arm exponent. -/
noncomputable section
namespace KiwiLean.R404.ArmScaleCost
open Finset
open scoped BigOperators

def runKernel (r b:ℝ)(i t:ℕ):ℝ:=∑j∈Ico i t, r^(j-i)*b^(t-(j+1))

theorem kernel_difference (r b:ℝ)(i t:ℕ):runKernel r b i t*(r-b)=r^(t-i)-b^(t-i):=by
  rw [runKernel,sum_Ico_eq_sum_range]
  have sums:(∑j∈range (t-i),r^((i+j)-i)*b^(t-(i+j+1)))=
      ∑j∈range (t-i),r^j*b^((t-i)-1-j):=by
    apply sum_congr rfl
    intro j _
    rw [show i+j-i=j by omega,show t-(i+j+1)=t-i-1-j by omega]
  rw [sums,geom_sum₂_mul]

theorem prefix_gap {r b:ℝ}(b0:0≤b)(br:b<r)(i t:ℕ):runKernel r b i t≤r^(t-i)/(r-b):=by
  rw [le_div_iff₀ (sub_pos.mpr br),kernel_difference]
  exact sub_le_self _ (pow_nonneg b0 _)

theorem suffix_gap {r b:ℝ}(b0:0≤b)(br:b<r)(i t:ℕ):runKernel b r i t≤r^(t-i)/(r-b):=by
  apply (le_div_iff₀ (sub_pos.mpr br)).mpr
  have H:=kernel_difference b r i t
  nlinarith only [H,pow_nonneg b0 (t-i)]

theorem cost_sum_comparison (u v:ℕ→ℝ){A B r b:ℝ} (A0:0≤A)(r0:0≤r)(i t:ℕ)
    (hu:∀ j∈Ico i t,u j≤A*r^(j-i))(hv:∀ j∈Ico i t,v j≤B*b^(t-(j+1)))
    (nz:∀j∈Ico i t,0≤v j):
    (∑j∈Ico i t,u j*v j)≤A*B*runKernel r b i t:=by
  rw [runKernel,mul_sum]
  apply sum_le_sum
  intro j hj
  exact (mul_le_mul (hu j hj) (hv j hj) (nz j hj) (mul_nonneg A0 (pow_nonneg r0 _))).trans_eq (by ring)

#print axioms prefix_gap
#print axioms suffix_gap
#print axioms cost_sum_comparison
end KiwiLean.R404.ArmScaleCost