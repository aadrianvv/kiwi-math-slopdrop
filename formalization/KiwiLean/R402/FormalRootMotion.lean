module

public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A simple specialized root lifts in a formal chart direction

Correct one coefficient at a time using the nonzero specialized
derivative. At the n-th step a correction of size τ^n does not
change lower coefficients, and its squared term starts strictly
higher than n. The stable coefficients give an actual formal root.
This is a formal supplier for a given simple (e.g. squarefree) root;
it does not assert that a repeated root stays repeated, or an
analytic/algebraic generic support construction.
-/

namespace KiwiLean.R402.FormalRootMotion

open Polynomial
open scoped PowerSeries

noncomputable section

variable {K : Type*} [Field K]

/-- Derivative at the chosen root after taking constant coefficients
of the polynomial family. -/
def baseSlope (p : Polynomial (PowerSeries K)) (a : K) : K :=
  (p.map (PowerSeries.constantCoeff (R:=K))).derivative.eval a

private theorem constant_eval (p : Polynomial (PowerSeries K)) (u : PowerSeries K) :
    PowerSeries.constantCoeff (p.eval u) =
      (p.map (PowerSeries.constantCoeff (R:=K))).eval (PowerSeries.constantCoeff u) :=
  (Polynomial.eval_map_apply (PowerSeries.constantCoeff (R:=K)) u).symm

private theorem constant_eval_derivative (p : Polynomial (PowerSeries K)) (u : PowerSeries K)
    {a : K} (center : PowerSeries.constantCoeff u = a) :
    PowerSeries.constantCoeff (p.derivative.eval u) = baseSlope p a := by
  rw [constant_eval,← Polynomial.derivative_map,center]
  rfl

/-- Truncated formal root, correcting order n+1 from order n. -/
def approximate (p : Polynomial (PowerSeries K)) (a : K) : ℕ → PowerSeries K
  | 0 => PowerSeries.C a
  | n+1 =>
    let u := approximate p a n
    u + PowerSeries.X^(n+1) * PowerSeries.C (-(PowerSeries.coeff (n+1) (p.eval u) / baseSlope p a))

private theorem coeff_correction (t : K) (n j : ℕ) :
    PowerSeries.coeff j (PowerSeries.X^n * PowerSeries.C t) = if j=n then t else 0 := by
  rw [mul_comm,PowerSeries.coeff_C_mul_X_pow]

private theorem stable_coefficient (p : Polynomial (PowerSeries K)) (a : K) (j n : ℕ)
    (earlier : j≤n) :
    PowerSeries.coeff j (approximate p a n) = PowerSeries.coeff j (approximate p a j) := by
  induction n with
  | zero =>
    have : j=0 := by omega
    subst j
    rfl
  | succ n previous =>
    by_cases equal : j=n+1
    · rw [equal]
    · rw [approximate,map_add,coeff_correction,ite_eq_right equal,add_zero]
      exact previous (by omega)

theorem approximate_constant (p : Polynomial (PowerSeries K)) (a : K) (n : ℕ) :
    PowerSeries.constantCoeff (approximate p a n) = a := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,stable_coefficient p a 0 n (Nat.zero_le n),
    approximate,PowerSeries.coeff_C,ite_eq_left rfl]

private theorem eval_correct_coeff (p : Polynomial (PowerSeries K)) (u : PowerSeries K)
    {r : ℕ} (rPos : 0<r) (c : K) {j : ℕ} (through : j≤r) :
    PowerSeries.coeff j (p.eval (u + PowerSeries.X^r * PowerSeries.C c)) =
      PowerSeries.coeff j (p.eval u) +
        (if j=r then PowerSeries.constantCoeff (p.derivative.eval u) * c else 0) := by
  let δ : PowerSeries K := PowerSeries.X^r * PowerSeries.C c
  obtain ⟨g,taylor⟩ := Polynomial.exists_mul_sq_add_linear_part_eq_eval_add p u δ
  have squareLarge : (PowerSeries.X : PowerSeries K)^(r+r) ∣ g*δ^2 := by
    refine ⟨g*(PowerSeries.C c)^2,?_⟩
    change g*(PowerSeries.X^r*PowerSeries.C c)^2 =
      PowerSeries.X^(r+r)*(g*(PowerSeries.C c)^2)
    rw [mul_pow,pow_add,pow_two (PowerSeries.X^r : PowerSeries K)]
    ring
  have noQuadratic : PowerSeries.coeff j (g*δ^2) = 0 :=
    PowerSeries.X_pow_dvd_iff.mp squareLarge j (by omega)
  change PowerSeries.coeff j (p.eval (u+δ)) = _
  rw [← taylor,map_add,map_add,noQuadratic,zero_add]
  rw [show p.derivative.eval u * δ =
    (p.derivative.eval u * PowerSeries.X^r) * PowerSeries.C c by dsimp [δ]; ac_rfl,
    PowerSeries.coeff_mul_C,PowerSeries.coeff_mul_X_pow']
  by_cases eq : j=r
  · subst j
    rw [ite_eq_left le_rfl,Nat.sub_self,PowerSeries.coeff_zero_eq_constantCoeff_apply,ite_eq_left rfl]
    exact add_comm _ _
  · rw [ite_eq_right (by omega : ¬ r≤j),zero_mul,ite_eq_right eq]
    exact add_comm _ _

private theorem approximate_root (p : Polynomial (PowerSeries K)) (a : K)
    (baseRoot : (p.map (PowerSeries.constantCoeff (R:=K))).eval a = 0)
    (simple : baseSlope p a ≠ 0) (n : ℕ) :
    ∀ j≤n, PowerSeries.coeff j (p.eval (approximate p a n)) = 0 := by
  induction n with
  | zero =>
    intro j zero
    have eq : j=0 := by omega
    rw [eq,PowerSeries.coeff_zero_eq_constantCoeff_apply,constant_eval,approximate_constant]
    exact baseRoot
  | succ n previous =>
    intro j through
    let u := approximate p a n
    let error := PowerSeries.coeff (n+1) (p.eval u)
    change PowerSeries.coeff j (p.eval (u+PowerSeries.X^(n+1)*
      PowerSeries.C (-(error / baseSlope p a)))) = 0
    rw [eval_correct_coeff p u (by omega) _ through]
    by_cases exactOrder : j=n+1
    · rw [exactOrder,ite_eq_left rfl,constant_eval_derivative p u (approximate_constant p a n)]
      change error + baseSlope p a * (-(error / baseSlope p a)) = 0
      rw [mul_neg,mul_comm (baseSlope p a) (error / baseSlope p a),div_mul_cancel₀ _ simple,add_neg_cancel]
    · rw [ite_eq_right exactOrder,add_zero]
      exact previous j (by omega)

/-- Use the stabilized coefficients to obtain an actual formal series. -/
def formalRoot (p : Polynomial (PowerSeries K)) (a : K) : PowerSeries K :=
  PowerSeries.mk (fun j => PowerSeries.coeff j (approximate p a j))

theorem formalRoot_constant (p : Polynomial (PowerSeries K)) (a : K) :
    PowerSeries.constantCoeff (formalRoot p a) = a := by
  rw [formalRoot,PowerSeries.constantCoeff_mk,approximate,PowerSeries.coeff_C,ite_eq_left rfl]

/-- The first coefficient is the usual implicit derivative, computed
from the actual coefficient of p(τ,a) and the specialized derivative. -/
theorem formalRoot_first (p : Polynomial (PowerSeries K)) (a : K) :
    PowerSeries.coeff 1 (formalRoot p a) =
      -(PowerSeries.coeff 1 (p.eval (PowerSeries.C a)) / baseSlope p a) := by
  rw [formalRoot,PowerSeries.coeff_mk]
  change PowerSeries.coeff 1 (PowerSeries.C a + PowerSeries.X^1 *
    PowerSeries.C (-(PowerSeries.coeff 1 (p.eval (PowerSeries.C a)) / baseSlope p a))) = _
  rw [map_add,coeff_correction,ite_eq_left rfl,PowerSeries.coeff_C_of_ne_zero (by omega),zero_add]

theorem formalRoot_eval_zero (p : Polynomial (PowerSeries K)) (a : K)
    (baseRoot : (p.map (PowerSeries.constantCoeff (R:=K))).eval a = 0)
    (simple : baseSlope p a ≠ 0) : p.eval (formalRoot p a) = 0 := by
  apply PowerSeries.ext
  intro n
  have close : (PowerSeries.X : PowerSeries K)^(n+1) ∣ formalRoot p a - approximate p a n := by
    apply PowerSeries.X_pow_dvd_iff.mpr
    intro j hj
    rw [map_sub,formalRoot,PowerSeries.coeff_mk,← stable_coefficient p a j n (by omega),sub_self]
  have evaluated := close.trans (Polynomial.sub_dvd_eval_sub (formalRoot p a) (approximate p a n) p)
  have zeroCoeff := PowerSeries.X_pow_dvd_iff.mp evaluated n (by omega)
  rw [map_sub,approximate_root p a baseRoot simple n n le_rfl,sub_zero] at zeroCoeff
  simpa only [map_zero] using zeroCoeff

end

end KiwiLean.R402.FormalRootMotion
