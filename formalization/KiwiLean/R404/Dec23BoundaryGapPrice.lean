import KiwiLean.R404.Dec23OneDefectBoundaryCover
import Mathlib.Algebra.Order.Field.GeomSum
noncomputable section
namespace KiwiLean.R404.Triangular.ArmMenger
open Set Function Pivotal RectPivotal GPSLocal MeasureTheory Real
open scoped Classical ENNReal BigOperators

theorem boundary_sides_independent (p:Icc (0:ℝ) 1)(x:Site){a:ℕ}(_a0:0<a)(j J:ℕ):
    (siteLaw p).real (loEdge x a j∩hiEdge x a j J)=
      (siteLaw p).real (loEdge x a j)*(siteLaw p).real (hiEdge x a j J):=by
  by_cases zero:j=0
  · simp only [loEdge,ite_eq_left zero,univ_inter,probReal_univ,one_mul]
  by_cases same:j=J
  · simp only [hiEdge,ite_eq_left same,inter_univ,probReal_univ,mul_one]
  rw [loEdge,hiEdge,ite_eq_right zero,ite_eq_right same]
  apply measureReal_inter_of_reads p ((finite_boxAround x (a*2^j-1)).subset inter_subset_left)
    ((finite_boxAround x (a*2^J)).subset inter_subset_left) _ (reads_threeAnnulus x a (a*2^j-1)) (reads_threeAnnulus x (a*2^(j+1)) (a*2^J))
  apply disjoint_left.mpr
  intro y h g;apply g.2
  have monotone:a*2^j≤a*2^(j+1):=Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.le_succ j))
  exact (show latticeDist x y≤a*2^j-1 from h.1).trans (Nat.sub_le_sub_right monotone _)

theorem one_defect_edge_cost (p:Icc (0:ℝ) 1)(x:Site){a:ℕ}(a0:0<a)(J:ℕ){r A B:ℝ}
    (r0:0≤r)(A0:0≤A)
    (base:(siteLaw p).real (edgeThree x a (a*2^J))≤A*r^J)
    (before:∀j≤J,(siteLaw p).real (loEdge x a j)≤A*r^j)
    (after:∀j≤J,(siteLaw p).real (hiEdge x a j J)≤B*r^(J-j)):
    (siteLaw p).real (edgeCap x a J)≤(A+(J+1:ℕ)*A*B)*r^J:=by
  let μ:=siteLaw p
  let piece(j:ℕ):=loEdge x a j∩hiEdge x a j J
  have one(j:ℕ)(hj:j≤J):μ.real (piece j)≤A*B*r^J:=by
    change (siteLaw p).real (loEdge x a j∩hiEdge x a j J) ≤ _
    rw [boundary_sides_independent p x a0 j J]
    have M:=mul_le_mul (before j hj) (after j hj) measureReal_nonneg (mul_nonneg A0 (pow_nonneg r0 _))
    apply M.trans_eq
    rw [show A*r^j*(B*r^(J-j))=A*B*(r^j*r^(J-j)) by ring,←pow_add,Nat.add_sub_of_le hj]
  apply (measureReal_union_le _ _).trans
  apply (add_le_add base (measureReal_biUnion_finset_le (μ:=μ) (Finset.range (J+1)) piece)).trans
  have sum:(∑j∈Finset.range (J+1),μ.real (piece j))≤(J+1:ℕ)*(A*B*r^J):=by
    refine (Finset.sum_le_sum (fun j hj=>one j (by have g:j<J+1:=Finset.mem_range.mp hj;omega))).trans_eq ?_
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  exact (add_le_add_right sum (A*r^J)).trans_eq (by ring)

theorem absorb_one_transition {r q:ℝ}(r0:0≤r)(margin:r<q)(J:ℕ):
    (J+1:ℕ)*r^J≤q^J/(1-r/q):=by
  have qp:=r0.trans_lt margin
  let z:=r/q
  have z0:0≤z:=div_nonneg r0 qp.le
  have z1:z<1:=(div_lt_one qp).mpr margin
  have simple:((J+1:ℕ):ℝ)*z^J≤∑i∈Finset.range (J+1),z^i:=by
    calc _=∑_i∈Finset.range (J+1),z^J:=by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
         _≤_:=Finset.sum_le_sum (fun i hi=>pow_le_pow_of_le_one z0 z1.le (by have h:=Finset.mem_range.mp hi;omega))
  have bound:(∑i∈Finset.range (J+1),z^i)≤1/(1-z):=by
    apply (le_div_iff₀ (sub_pos.mpr z1)).mpr
    rw [geom_sum_mul_of_le_one z1.le]
    exact sub_le_self _ (pow_nonneg z0 _)
  have pay:=mul_le_mul_of_nonneg_right (simple.trans bound) (pow_nonneg qp.le J)
  calc ((J+1:ℕ):ℝ)*r^J=(((J+1:ℕ):ℝ)*z^J)*q^J:=by
          rw [mul_assoc,←mul_pow,show z*q=r by exact div_mul_cancel₀ _ qp.ne']
       _≤_:=pay
       _=_:=by dsimp only [z];ring

#print axioms boundary_sides_independent
#print axioms one_defect_edge_cost
#print axioms absorb_one_transition
end KiwiLean.R404.Triangular.ArmMenger