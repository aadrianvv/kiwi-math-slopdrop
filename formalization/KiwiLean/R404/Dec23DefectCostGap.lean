import KiwiLean.R404.Dec23DefectDyadicPrice
import Mathlib.Algebra.Ring.GeomSum
/-! Six local rays need any strictly larger dyadic exponent than four.
The exceptional-site scale sum has then the four-ray cost, not a logarithm. -/
noncomputable section
namespace KiwiLean.R404.Triangular.ArmMenger
open Set Finset MeasureTheory Real
open scoped BigOperators ENNReal Classical

theorem dyadic_cost_convolution {A B r b:ℝ}(A0:0≤A)(B0:0≤B)(b0:0≤b)(br:b<r)
    (J:ℕ)(q h:ℕ→ℝ)(nonh:∀j∈Finset.Ico 2 (J+2),0≤h j)
    (q4:∀j∈Finset.Ico 2 (J+2),q j≤A*r^j)(h6:∀j∈Finset.Ico 2 (J+2),h j≤B*b^(J+2-j)):
    ∑j∈Finset.Ico 2 (J+2),q j*h j≤A*B*r^(J+3)/(r-b):=by
  let U:=Finset.Ico 2 (J+2)
  have r0:=b0.trans br.le
  have cmp:(∑j∈U,q j*h j)≤A*B*(∑j∈U,r^j*b^(J+2-j)):=by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    exact (mul_le_mul (q4 j hj) (h6 j hj) (nonh j hj) (mul_nonneg A0 (pow_nonneg r0 _))).trans_eq (by ring)
  apply (le_div_iff₀ (sub_pos.mpr br)).mpr
  calc _≤(A*B*(∑j∈U,r^j*b^(J+2-j)))*(r-b):=mul_le_mul_of_nonneg_right cmp (sub_nonneg.mpr br.le)
       _≤A*B*((∑j∈Finset.range (J+3),r^j*b^((J+3)-1-j))*(r-b)):=by
          rw [mul_assoc]
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg A0 B0)
          apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr br.le)
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro j hj;exact Finset.mem_range.mpr (by have u: j<J+2:=(Finset.mem_Ico.mp hj).2;omega)
          · intro j _ _;exact mul_nonneg (pow_nonneg r0 _) (pow_nonneg b0 _)
       _=A*B*(r^(J+3)-b^(J+3)):=by rw [geom_sum₂_mul]
       _≤A*B*r^(J+3):=mul_le_mul_of_nonneg_left (sub_le_self _ (pow_nonneg b0 _)) (mul_nonneg A0 B0)

theorem pivot_four_cost_from_six_gap {c:Site}{T:ℕ}(x:Board c T)(p:Icc (0:ℝ) 1)(J:ℕ)
    (room:boxAround x.val (2^(J+3)+1)⊆boxAround c T)
    (away:Disjoint (boxAround x.val (2^(J+3)+1)) (boxAround c 1∪{y|latticeDist c y=T}))
    {A B r b:ℝ}(A0:0≤A)(B0:0≤B)(b0:0≤b)(br:b<r)
    (small:phaseCost p 4 x.val 4 (2^(J+3))≤B*b^(J+1))
    (large:phaseCost p 2 x.val 3 (2^(J+2)-1)≤A*r^(J+2))
    (q4:∀j∈Finset.Ico 2 (J+2),phaseCost p 2 x.val 3 (2^j-1)≤A*r^j)
    (h6:∀j∈Finset.Ico 2 (J+2),phaseCost p 4 x.val (2^(j+1)) (2^(J+3))≤B*b^(J+2-j)):
    (siteLaw p).real (positiveFlag c T x)≤(B*r+A*r^2+A*B*r^3/(r-b))*r^J:=by
  have conv:=dyadic_cost_convolution A0 B0 b0 br J _ _ (fun _ _=>measureReal_nonneg) q4 h6
  have seed:=small.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ b0 br.le _) B0)
  apply (dyadic_pivot_price x p J room away).trans
  apply (add_le_add (add_le_add seed large) conv).trans_eq
  rw [pow_add r J 1,pow_add r J 2,pow_add r J 3,pow_one]
  ring

#print axioms dyadic_cost_convolution
#print axioms pivot_four_cost_from_six_gap
end KiwiLean.R404.Triangular.ArmMenger