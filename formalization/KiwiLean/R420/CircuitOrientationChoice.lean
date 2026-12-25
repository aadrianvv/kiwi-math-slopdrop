import KiwiLean.R420.CircuitArrangement
import KiwiLean.R420.CircuitInteriorGeometry

/-! Always orient a physical wall so the negative simplex is the smaller
one. A feasible positive wall cannot be a one-signed relation. Choosing a
new distinguished positive coordinate of the normalized relation reverses
the orientation when needed, including a flip inserting or deleting one
vertex. The zero hyperplane is unchanged. -/
noncomputable section
namespace KiwiLean.R420.Wall
open Module
set_option autoImplicit false
variable {V : Type*} [Fintype V] {d : ℕ} {θ : Fin d→V→ℝ}
    {C : Finset V} {c t : V→ℝ} {w : V}

theorem scale_value (a : ℝ) (b c : V→ℝ) : value (a • c) b=a*value c b := by
  simp only [value,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _=>mul_left_comm _ _ _

theorem choose_small_negative (R : NormalizedRelation θ C w c)
    (positive : ∀j,0<t j) (wall : value c t=0) :
    ∃ (v : V) (q : V→ℝ),NormalizedRelation θ C v q ∧
      (DualPivot.minusPart C q).card≤(DualPivot.plusPart C q).card ∧
      ∀b,value q b=0 ↔ value c b=0 := by
  classical
  by_cases order : (DualPivot.minusPart C c).card≤(DualPivot.plusPart C c).card
  · exact ⟨w,c,R,order,fun _=>Iff.rfl⟩
  have some : ∃j∈C,c j<0 := by
    by_contra! h
    have nonneg (j : V) : 0≤t j*c j := mul_nonneg (positive j).le (by
      by_cases hj : j∈C
      · exact h j hj
      rw [R.offC j hj])
    have swift := Finset.single_le_sum (f:=fun j=>t j*c j) (fun j _=>nonneg j) (Finset.mem_univ w)
    change t w*c w≤value c t at swift
    rw [wall,R.one,mul_one] at swift
    exact (positive w).not_ge swift
  obtain ⟨v,vC,vn⟩ := some
  let a := (c v)⁻¹
  have an : a<0 := inv_lt_zero.mpr vn
  let q := a • c
  have vals (j) : q j=a*c j := rfl
  have norm : NormalizedRelation θ C v q := ⟨vC,(vals v).trans (inv_mul_cancel₀ vn.ne),fun j hj=>by
    rw [vals,R.offC _ hj,mul_zero],fun h hh=>by rw [scale_value,R.annihilate _ hh,mul_zero]⟩
  have swap₁ : DualPivot.minusPart C q=DualPivot.plusPart C c := by
    ext x
    simp only [DualPivot.minusPart,DualPivot.plusPart,Finset.mem_filter,vals]
    apply and_congr_right
    intro _
    exact ⟨fun hx=>pos_of_mul_neg_right hx an.le,fun hx=>mul_neg_of_neg_of_pos an hx⟩
  have swap₂ : DualPivot.plusPart C q=DualPivot.minusPart C c := by
    ext x
    simp only [DualPivot.minusPart,DualPivot.plusPart,Finset.mem_filter,vals]
    apply and_congr_right
    intro _
    exact ⟨fun hx=>neg_of_mul_pos_right hx an.le,fun hx=>mul_pos_of_neg_of_neg an hx⟩
  exact ⟨v,q,norm,by rw [swap₁,swap₂];omega,fun b=>by rw [scale_value,mul_eq_zero];simp [an.ne]⟩

#print axioms choose_small_negative
end KiwiLean.R420.Wall
