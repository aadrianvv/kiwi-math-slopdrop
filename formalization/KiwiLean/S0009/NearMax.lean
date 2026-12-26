import KiwiLean.S0009.Cell
import KiwiLean.S0009.Density

/-! A continuous maximizer forces a high lattice count nearby. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter Real MeasureTheory ProbabilityTheory
open scoped Topology

def patch (n : ℕ) (u q ε : ℝ) :=
  Finset.Icc ⌈(u-ε)*√n⌉ ⌊(u+q+ε)*√n⌋

lemma patch_mem {n : ℕ} (p : 0 < n) {u q ε : ℝ} {z : ℤ} :
    z ∈ patch n u q ε ↔ (z:ℝ)/√n ∈ Icc (u-ε) (u+q+ε) := by
  rw [patch,Finset.mem_Icc,Int.ceil_le,Int.le_floor,mem_Icc,
    le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]

lemma patch_size {n : ℕ} {u q ε : ℝ} (qp : 0 < q) (ep : 0 < ε) (l : 1 ≤ ε*√n) :
    ((patch n u q ε).card : ℝ) ≤ (q+3*ε)*√n := by
  unfold patch
  rw [Int.card_Icc]
  by_cases e : ⌊(u+q+ε)*√n⌋+1-⌈(u-ε)*√n⌉ < 0
  · rw [Int.toNat_of_nonpos e.le,Nat.cast_zero];positivity
  rw [←Int.cast_natCast,Int.toNat_of_nonneg (not_lt.mp e)]
  push_cast
  linarith [Int.floor_le ((u+q+ε)*√n),Int.le_ceil ((u-ε)*√n)]

namespace Tracked
variable {w : Path} {n : ℕ} {f L : ℝ → ℝ} {ε : ℝ} (h : Tracked w n f ε)
include h

lemma patch_cover (p : 0 < n) (u q : ℝ) :
    occupation f u (u+q) ⊆ spent w n (patch n u q ε) := by
  rintro t ⟨t0,a,b⟩
  obtain ⟨i,l,c⟩ := cell_cover p t0
  have E := abs_le.mp (h i l t c)
  exact in_spent.mpr ⟨i,l,(patch_mem p).mpr ⟨by linarith,by linarith⟩,c⟩

lemma high_near (p : 0 < n) {u A q : ℝ} {M : ℕ}
    (D : Density f L) (ap : 0 < A) (qp : 0 < q)
    (wide : ∀ y ∈ Icc u (u+q), max (L u/2) (L u-1/A) ≤ L y)
    (ep : 0 < ε) (l : 1 ≤ ε*√n) (qM : A*L u+2 ≤ M)
    (small : 3*ε*M < q) (pos : 0 < L u) :
    ∃ z : ℤ, (z:ℝ)/√n ∈ Icc (u-ε) (u+q+ε) ∧ 0 < gridCount w n z ∧
      (A*L u-2)*√n < A*gridCount w n z := by
  let Z := patch n u q ε
  let H := max 0 (A*L u-2)
  have S : 0 < √n := by positivity
  have C : q*(A*max (L u/2) (L u-1/A)) > (q+3*ε)*H := by
    rcases le_total (A*L u-2) 0 with r|r
    · rw [show H = 0 from max_eq_left r,mul_zero]
      exact mul_pos qp (mul_pos ap (lt_of_lt_of_le (by positivity) (le_max_left _ _)))
    rw [show H = A*L u-2 from max_eq_right r]
    have B : A*L u-1 ≤ A*max (L u/2) (L u-1/A) := by
      apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_right _ _) ap.le)
      rw [mul_sub,mul_one_div,div_self ap.ne']
    linarith [mul_le_mul_of_nonneg_left B qp.le,mul_le_mul_of_nonneg_left qM ep.le]
  have F := D.lower (show u ≤ u+q by linarith) wide
  rw [add_sub_cancel_left] at F
  have E := mul_le_mul_of_nonneg_left (F.trans
    (measureReal_mono (h.patch_cover p u q) (spent_finite w p Z))) ap.le
  rw [spent_cost w p,←mul_div_assoc] at E
  obtain ⟨z,zZ,B⟩ : ∃ z ∈ Z, H*√n < A*gridCount w n z := by
    by_contra! r
    have B := Finset.sum_le_sum r
    rw [←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul] at B
    have T : (Z.card:ℝ)*(H*√n) ≤ (q+3*ε)*H*n := by
      have hn : 0 ≤ H := le_max_left _ _
      apply (mul_le_mul_of_nonneg_right (patch_size qp ep l) (by positivity : 0 ≤ H*√n)).trans
      linarith [congrArg (fun x => (q+3*ε)*H*x) (sq_sqrt (Nat.cast_nonneg (α := ℝ) n))]
    have Q := E.trans ((div_le_iff₀ (by positivity : (0:ℝ) < n)).mpr (B.trans T))
    linarith
  have H0 : 0 ≤ H := le_max_left _ _
  refine ⟨z,(patch_mem p).mp zZ,?_,lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right (le_max_right _ _) S.le) B⟩
  by_contra! e
  rw [Nat.eq_zero_of_le_zero e,Nat.cast_zero,mul_zero] at B
  exact (not_lt_of_ge (mul_nonneg H0 S.le)) B

end Tracked
end KiwiLean.S0009
