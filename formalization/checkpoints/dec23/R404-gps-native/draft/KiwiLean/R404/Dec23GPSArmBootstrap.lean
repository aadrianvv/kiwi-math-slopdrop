import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! The double induction at the heart of GPS Lemma 8.4. The three
localized probabilities at a potential pivotal have distinct dependencies:
the first two decrease the outer shell and the third increases the inner
shell at *the same* outer scale. A one-dimensional induction in annular
width alone would be circular. At fixed bounded physical time the small
mesoscopic cutoff absorbs the cubic normalized error. -/
noncomputable section
open Real Finset
open scoped BigOperators
namespace KiwiLean.R404.GPSArms

/-- Uniform bootstrap for the true three-zone nonlinear recurrence after
dividing by the unmarked four-arm power. The estimate is independent of the
number of microscopic levels J. -/
theorem dyadic_bootstrap (X : ℕ→ℕ→ℝ) (nn : ∀i j,0≤X i j) {Q A β : ℝ} (q : 0≤Q) (ac : 0<A) (b1 : 1<β)
    (J : ℕ) (small : Q*β^J*(2*A)^3≤β-1)
    (close : ∀i j,j≤ i+5→X i j≤2*A)
    (recurrence : ∀i j,i+5<j→X i j≤A+A*Q*∑n∈Ico i j,
      β^n*X 0 (n-3)*X i (n-3)*X (n+2) j) :
    ∀j≤J,∀i,X i j≤2*A := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j earlier =>
    intro bound i
    let P (d : ℕ) := ∀a,j-a=d→X a j≤2*A
    have H (d : ℕ) : P d := by
      induction d using Nat.strong_induction_on with
      | h d inner =>
        rintro a eq
        by_cases short : j≤a+5
        · exact close a j short
        have dom (n : ℕ) (mem : n∈Ico a j) : β^n*X 0 (n-3)*X a (n-3)*X (n+2) j ≤ β^n*(2*A)^3 := by
          obtain ⟨le,lt⟩:=mem_Ico.mp mem
          have out : n-3<j := by omega
          have H1 := earlier (n-3) out (out.le.trans bound) 0
          have H2 := earlier (n-3) out (out.le.trans bound) a
          have H3 := inner (j-(n+2)) (show j-(n+2)<d by omega) (n+2) rfl
          calc
            _ ≤ β^n*(2*A)*(2*A)*(2*A) := by
              gcongr <;> first | exact nn _ _ | positivity
            _ = _ := by ring
        have pos : 0≤β := (zero_lt_one.trans b1).le
        have sum := Finset.sum_le_sum dom
        rw [←Finset.sum_mul] at sum
        have subset : Ico a j ⊆ range j := fun n h=>mem_range.mpr (mem_Ico.mp h).2
        have entire := Finset.sum_le_sum_of_subset_of_nonneg subset (fun n _ _ => pow_nonneg pos n)
        have top : ∑n∈range j,β^n ≤ β^J/(β-1) := by
          rw [le_div_iff₀ (sub_pos.mpr b1),geom_sum_mul]
          exact (sub_le_self _ zero_le_one).trans (pow_le_pow_right₀ b1.le bound)
        have cub : 0≤(2*A)^3 := by positivity
        have price := sum.trans (mul_le_mul_of_nonneg_right (entire.trans top) cub)
        have z : Q*(β^J/(β-1)*(2*A)^3)≤1 := by
          rw [show Q*(β^J/(β-1)*(2*A)^3)=Q*β^J*(2*A)^3/(β-1) by ring,div_le_one (sub_pos.mpr b1)]
          exact small
        have cost := (mul_le_mul_of_nonneg_left price q).trans z
        have h := recurrence a j (lt_of_not_ge short)
        rw [mul_assoc] at h
        linarith only [h,mul_le_mul_of_nonneg_left cost ac.le]
    exact H (j-i) i rfl

/-- The actual exponent left by two-dimensional shell counting and a
single new critical four-arm pivot is geometric with ratio 2^(3/4). -/
theorem shell_weight (n : ℕ) :
    (2^(n:ℕ):ℝ)^2 / (2^(n:ℕ):ℝ)^(5/4:ℝ)=(2^(3/4:ℝ):ℝ)^n := by
  have P : 0<(2:ℝ)^n := by positivity
  rw [←Real.rpow_natCast,←Real.rpow_sub P,show ((2:ℕ):ℝ)-5/4=3/4 by norm_num,
    ←Real.rpow_natCast,←Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
  rw [←Real.rpow_natCast,←Real.rpow_mul (by norm_num : (0:ℝ)≤2),mul_comm]
#print axioms dyadic_bootstrap
#print axioms shell_weight
end KiwiLean.R404.GPSArms
