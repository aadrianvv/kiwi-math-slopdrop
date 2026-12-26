import KiwiLean.R033.DegreeDrop
import Mathlib.Algebra.Polynomial.Reverse
/-! Reduction of the original global positivity event to four compact
unit-interval tests. The reciprocal is taken at the advertised degree, not
at the accidental true degree. Testing the reversed polynomial at 0
therefore enforces the strictly positive leading coefficient. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Polynomial Set
def printedReverse (n:ℕ) (u:ℕ→ℝ) : ℝ[X] := kac (n+1) (fun j=>u (n-j))

theorem reverse_is_reflect (n:ℕ) (u:ℕ→ℝ) :
    printedReverse n u = reflect n (kac (n+1) u) := by
  ext i
  rw [coeff_reflect,kac_coeff]
  by_cases h:i≤n
  · rw [revAt_le h,ite_eq_left (by omega)]
    simp [printedReverse,kac_coeff,h]
  · have H : n < i :=Nat.lt_of_not_ge h
    rw [revAt_eq_self_of_lt H,ite_eq_right (by omega)]
    simp [printedReverse,kac_coeff,H]

theorem reverse_eval (n:ℕ) (u:ℕ→ℝ) {x:ℝ} (hx:x≠0) :
    (printedReverse n u).eval x⁻¹ * x^n = (kac (n+1) u).eval x := by
  let : Invertible x := invertibleOfNonzero hx
  have hn:(kac (n+1) u).natDegree≤n := by
    apply natDegree_le_iff_coeff_eq_zero.mpr;intro j hj
    rw [kac_coeff,ite_eq_right (by omega)]
  simpa only [reverse_is_reflect,invOf_eq_inv,eval₂_id] using
    eval₂_reflect_mul_pow (RingHom.id _) x n (kac (n+1) u) hn

def twoSigns (p:ℝ[X]):Prop := ∀r∈Icc (0:ℝ) 1,0<p.eval r ∧ 0<p.eval (-r)

theorem signs_at (p:ℝ[X]) (h:twoSigns p) (x:ℝ) (small:|x|≤1):0<p.eval x:=by
  rcases le_total 0 x with H|H
  · exact (h x ⟨H,by simpa only [abs_of_nonneg H] using small⟩).1
  · have ok:-x∈Icc (0:ℝ) 1:=⟨neg_nonneg.mpr H,by simpa only [abs_of_nonpos H] using small⟩
    simpa only [neg_neg] using (h (-x) ok).2

theorem four_compact_charts (k:ℕ) (u:ℕ→ℝ) :
    (0<u (2*k) ∧ ∀x,0<(kac (2*k+1) u).eval x) ↔
      twoSigns (kac (2*k+1) u) ∧ twoSigns (printedReverse (2*k) u) := by
  let n:=2*k
  have powpos (x:ℝ) (hx:x≠0):0<x^n:=by
    dsimp [n];rw [pow_mul];exact pow_pos (sq_pos_of_ne_zero hx) _
  constructor
  · rintro ⟨top,h⟩
    refine ⟨fun r _=>⟨h r,h (-r)⟩,?_⟩
    have R (z:ℝ):0<(printedReverse n u).eval z:=by
      by_cases hz:z=0
      · subst z;simpa only [printedReverse,←Polynomial.coeff_zero_eq_eval_zero,kac_coeff,Nat.zero_lt_succ,ite_true,Nat.sub_zero] using top
      · have rev:=reverse_eval n u (inv_ne_zero hz)
        rw [inv_inv] at rev
        exact pos_of_mul_pos_left (rev ▸ h z⁻¹) (powpos _ (inv_ne_zero hz)).le
    exact fun r _=>⟨R r,R (-r)⟩
  · rintro ⟨f,g⟩
    have top:= (g 0 ⟨le_rfl,zero_le_one⟩).1
    refine ⟨?_,?_⟩
    · simpa only [printedReverse,←Polynomial.coeff_zero_eq_eval_zero,kac_coeff,Nat.zero_lt_succ,ite_true,Nat.sub_zero] using top
    · intro x
      by_cases small:|x|≤1
      · exact signs_at _ f _ small
      · have big : 1 < |x| :=lt_of_not_ge small
        have nz:x≠0:=by intro e;norm_num [e] at big
        have sm:|x⁻¹|≤1:=by rw [abs_inv];exact inv_le_one_of_one_le₀ big.le
        rw [←reverse_eval (2*k) u nz]
        exact mul_pos (signs_at _ g _ sm) (powpos _ nz)
#print axioms reverse_eval
#print axioms four_compact_charts
end KiwiLean.R033
