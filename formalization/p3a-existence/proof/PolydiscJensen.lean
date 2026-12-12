import PolydiscDenominatorStability
import Mathlib.Analysis.Polynomial.MahlerMeasure
open Polynomial
namespace KiwiLean.P3a
open scoped BigOperators

theorem stable_disc_mahler_eq_constant_norm (P : Polynomial ℂ)
    (h : ∀ z,‖z‖<1 → P.eval z≠0) :
    P.mahlerMeasure=‖P.coeff 0‖ := by
  have hp : P≠0 := by
    intro he
    exact h 0 (by norm_num) (by simp [he])
  have hr (z : ℂ) (hz : z∈P.roots) : 1≤‖z‖ :=
    le_of_not_gt (fun hl => h z hl ((Polynomial.mem_roots hp).mp hz))
  rw [Polynomial.mahlerMeasure_eq_leadingCoeff_mul_prod_roots,
    (IsAlgClosed.splits P).coeff_zero_eq_leadingCoeff_mul_prod_roots]
  have H (s : Multiset ℂ) : ‖s.prod‖=(s.map norm).prod := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih => rw [Multiset.prod_cons,Multiset.map_cons,Multiset.prod_cons,norm_mul,ih]
  simp only [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,H]
  congr 1
  apply congrArg (fun T : Multiset ℝ => T.prod)
  exact Multiset.map_congr rfl fun z hz => max_eq_right (hr z hz)

/-- Complex monomial slices of a stable polynomial have the same unit
constant and log Mahler measure zero, also for arbitrary phase choices. -/
noncomputable def polyDiscMonomialSlice {σ : Type*} (V : MvPolynomial σ ℤ)
    (w : σ→ℕ) (u : σ→ℂ) : Polynomial ℂ :=
  MvPolynomial.eval₂ (Polynomial.C.comp (algebraMap ℤ ℂ))
    (fun i => Polynomial.C (u i)*Polynomial.X^w i) V

theorem eval_polyDiscMonomialSlice {σ : Type*} (V : MvPolynomial σ ℤ)
    (w : σ→ℕ) (u : σ→ℂ) (z : ℂ) :
    (polyDiscMonomialSlice V w u).eval z =
      MvPolynomial.eval₂ (algebraMap ℤ ℂ) (fun i => u i*z^w i) V := by
  rw [polyDiscMonomialSlice]
  change Polynomial.evalRingHom z (MvPolynomial.eval₂ _ _ V) = _
  rw [MvPolynomial.hom_eval₂]
  have hcomp : (Polynomial.evalRingHom z).comp (Polynomial.C.comp (algebraMap ℤ ℂ)) =
      algebraMap ℤ ℂ := by ext a; simp
  rw [hcomp]
  simp

theorem constant_polyDiscMonomialSlice {σ : Type*} (V : MvPolynomial σ ℤ)
    (w : σ→ℕ) (hw : ∀ i,0<w i) (u : σ→ℂ) :
    (polyDiscMonomialSlice V w u).coeff 0 = (MvPolynomial.constantCoeff V:ℤ) := by
  rw [Polynomial.coeff_zero_eq_eval_zero,eval_polyDiscMonomialSlice]
  have H (i : σ) : u i*(0:ℂ)^w i=0 := by rw [zero_pow (hw i).ne',mul_zero]
  rw [funext H]
  exact congrArg (fun f : MvPolynomial σ ℤ →+* ℂ => f V)
    (MvPolynomial.eval₂Hom_zero' (algebraMap ℤ ℂ))

theorem polydisc_stable_monomial_slice_log_mahler {σ : Type*}
    (V : MvPolynomial σ ℤ) (hV : IsUnit (MvPolynomial.constantCoeff V))
    (hnz : ∀ z : σ→ℂ, (∀ i,‖z i‖<1) → MvPolynomial.eval₂ (algebraMap ℤ ℂ) z V≠0)
    (w : σ→ℕ) (hw : ∀ i,0<w i) (u : σ→ℂ) (hu : ∀ i,‖u i‖≤1) :
    (polyDiscMonomialSlice V w u).logMahlerMeasure=0 := by
  rw [Polynomial.logMahlerMeasure_eq_log_MahlerMeasure,stable_disc_mahler_eq_constant_norm,
    constant_polyDiscMonomialSlice V w hw u,Complex.norm_intCast]
  rcases Int.isUnit_iff.mp hV with h|h <;> simp [h]
  intro z hz
  rw [eval_polyDiscMonomialSlice]
  apply hnz
  intro i
  rw [norm_mul,norm_pow]
  calc
    _ ≤ 1*‖z‖^w i := mul_le_mul_of_nonneg_right (hu i) (pow_nonneg (norm_nonneg _) _)
    _ < 1 := by rw [one_mul]; exact pow_lt_one₀ (norm_nonneg _) hz (hw i).ne'

#print axioms polydisc_stable_monomial_slice_log_mahler
end KiwiLean.P3a
