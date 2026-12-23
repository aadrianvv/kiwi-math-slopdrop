import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! No sharp variable-inner exponent is necessary. A rooted row is
normalized at the sharp microscopic four-arm rate, an annular row at a
weaker power. The apparent rooted factor k^j is exactly canceled at the
outer shell; cutting off the inner shell sum yields a genuinely positive
power. There is no separate quasi-multiplicativity input in this lemma. -/
noncomputable section
open Real Finset
open scoped BigOperators
namespace KiwiLean.R404.GPSArms

theorem row_sum {β κ γ δ:ℝ} (k0:0<κ) (g1:1<γ) (eq:κ*γ=β) (d0:0<δ) (gap:δ≤γ-1)
    (j K:ℕ) (room:K≤j):
    κ^j*(∑n∈range K,γ^n)≤β^j/δ * (1/γ)^(j-K):=by
  have gp:0<γ:=zero_lt_one.trans g1
  have gs:∑n∈range K,γ^n≤γ^K/δ:=by
    apply (le_div_iff₀ d0).mpr
    calc _ ≤ (∑n∈range K,γ^n)*(γ-1):=mul_le_mul_of_nonneg_left gap (Finset.sum_nonneg (fun _ _=>pow_nonneg gp.le _))
         _ = γ^K-1:=geom_sum_mul _ _
         _ ≤ γ^K:=sub_le_self _ zero_le_one
  apply (mul_le_mul_of_nonneg_left gs (pow_nonneg k0.le _)).trans_eq
  rw [←eq,mul_pow,div_pow,one_pow]
  have ng:γ^(j-K)*γ^K=γ^j:=by rw [←pow_add,Nat.sub_add_cancel room]
  field_simp [gp.ne',d0.ne'];linear_combination κ^j*ng.symm

/-- The diagonal inward induction at a fixed outer j is still essential.
The interaction scale beta and the clock smallness scale beta^J are
unchanged even though the row exponents depend on the inner index i. -/
theorem two_power_bootstrap (X:ℕ→ℕ→ℝ) (nn:∀i j,0≤X i j) {Q A β δ:ℝ}
    (q:0≤Q) (ac:0<A) (b1:1≤β) (d0:0<δ) (κ γ:ℕ→ℝ) (k0:∀i,0<κ i) (g1:∀i,1<γ i)
    (row:∀i,κ i*γ i=β) (gap:∀i,δ≤γ i-1) (J:ℕ) (small:Q*β^J*(2*A)^3≤δ)
    (close:∀i j,j≤i+5→X i j≤2*A)
    (recurrence:∀i j,i+5<j→X i j≤A+A*Q*(κ i)^j*∑n∈Ico i j,
      (γ i)^n*X 0 (n-3)*X i (n-3)*X (n+2) j):
    ∀j≤J,∀i,X i j≤2*A:=by
  intro j
  induction j using Nat.strong_induction_on with
  | h j earlier=>
    intro bound i
    let P (d:ℕ):=∀a,j-a=d→X a j≤2*A
    have H (d:ℕ):P d:=by
      induction d using Nat.strong_induction_on with
      | h d inner=>
        rintro a eq
        by_cases short:j≤a+5
        · exact close a j short
        have G:0≤γ a:=(zero_lt_one.trans (g1 a)).le
        have dom (n:ℕ) (mem:n∈Ico a j):(γ a)^n*X 0 (n-3)*X a (n-3)*X (n+2) j≤(γ a)^n*(2*A)^3:=by
          obtain ⟨le,lt⟩:=mem_Ico.mp mem
          have out:n-3<j:=by omega
          have L:=earlier _ out (out.le.trans bound) 0
          have M:=earlier _ out (out.le.trans bound) a
          have R:=inner (j-(n+2)) (show j-(n+2)<d by omega) (n+2) rfl
          calc _≤(γ a)^n*(2*A)*(2*A)*(2*A):=by gcongr <;> first | exact nn _ _ | exact L | exact M | exact R | positivity
               _=_:=by ring
        have I:Ico a j⊆range j:=fun n hn=>mem_range.mpr (mem_Ico.mp hn).2
        have boundSum:=Finset.sum_le_sum dom
        rw [←Finset.sum_mul] at boundSum
        have full:=Finset.sum_le_sum_of_subset_of_nonneg I (fun n _ _=>pow_nonneg G n)
        have price:=row_sum (k0 a) (g1 a) (row a) d0 (gap a) j j le_rfl
        simp only [Nat.sub_self,pow_zero,mul_one] at price
        have cap:0≤(2*A)^3:=by positivity
        have shell: (κ a)^j*(∑n∈Ico a j,(γ a)^n*X 0 (n-3)*X a (n-3)*X (n+2) j)≤β^J/δ*(2*A)^3:=by
          apply (mul_le_mul_of_nonneg_left (boundSum.trans (mul_le_mul_of_nonneg_right full cap)) (pow_nonneg (k0 a).le _)).trans
          rw [←mul_assoc]
          exact mul_le_mul_of_nonneg_right (price.trans (div_le_div_of_nonneg_right (pow_le_pow_right₀ b1 bound) d0.le)) cap
        have unit:Q*(β^J/δ*(2*A)^3)≤1:=by
          rw [show Q*(β^J/δ*(2*A)^3)=Q*β^J*(2*A)^3/δ by ring,div_le_one d0];exact small
        have absorb:=(mul_le_mul_of_nonneg_left shell q).trans unit
        have result:=recurrence a j (lt_of_not_ge short)
        rw [mul_assoc (A*Q),mul_assoc A] at result
        exact result.trans (by linarith only [mul_le_mul_of_nonneg_left absorb ac.le])
    exact H (j-i) i rfl

#print axioms row_sum
#print axioms two_power_bootstrap
end KiwiLean.R404.GPSArms
