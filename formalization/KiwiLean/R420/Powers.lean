module

public import KiwiLean.R420.Socle
public import Mathlib.Algebra.Polynomial.Roots

/-! # Cancelling products of equal linear forms

A polynomial coefficient comparison removes one copy at a time.
Only the absence of a lower socle is needed for cancellation. -/
public section
noncomputable section
namespace KiwiLean.R420
open Polynomial
set_option autoImplicit false

variable {K A : Type*} [Field K] [CharZero K] [CommRing A] [Algebra K A]
    {U : Submodule K A} {tr : A →ₗ[K] K} {d i j : ℕ}

theorem mixed_first {x v w : A}
    (h : ∀ t : K, x * (t • v + w)^(j+1) = 0) : x * v * w^j = 0 := by
  apply (Module.forall_dual_apply_eq_zero_iff K _).mp
  intro f
  let c (r : ℕ) := f (x * (v^r * w^(j+1-r) * (j+1).choose r))
  let p : K[X] := ∑ r ∈ Finset.range (j+1+1), C (c r) * X^r
  have z : p = 0 := by
    apply Polynomial.funext
    intro t
    rw [eval_zero,← map_zero f,← h t,add_pow,Finset.mul_sum,map_sum]
    unfold p
    rw [eval_finsetSum]
    apply Finset.sum_congr rfl
    intro r _
    rw [eval_mul,eval_C,eval_pow,eval_X,smul_pow,smul_mul_assoc,smul_mul_assoc,
      mul_smul_comm,map_smul,smul_eq_mul,mul_comm]
  have h1 := congrArg (fun q : K[X] => q.coeff 1) z
  change p.coeff 1 = (0 : K[X]).coeff 1 at h1
  unfold p at h1
  rw [finsetSum_coeff,Finset.sum_eq_single 1,coeff_C_mul_X_pow,ite_eq_left rfl,
    coeff_zero] at h1
  · simp only [c,pow_one,Nat.add_sub_cancel,Nat.choose_one_right,← mul_assoc] at h1
    rw [mul_comm _ ((↑(j+1)):A),← nsmul_eq_mul,
      map_nsmul,nsmul_eq_mul] at h1
    exact (mul_eq_zero.mp h1).resolve_left (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
  · intro r _ ne
    rw [coeff_C_mul_X_pow,ite_eq_right ne.symm]
  simp

theorem Socle.strip_powers (soc : Socle U d tr) (bound : i+j ≤ d)
    {x : A} (hx : x ∈ U ^ i) (h : ∀ w ∈ U, x * w^j = 0) : x = 0 := by
  induction j generalizing i x with
  | zero => simpa only [pow_zero,mul_one] using h 0 U.zero_mem
  | succ j ih =>
    apply soc.lower i (by omega) _ hx
    intro v hv
    rw [mul_comm]
    apply ih (i:=i+1) (by omega)
    · rw [pow_succ]
      exact Submodule.mul_mem_mul hx hv
    intro w hw
    exact mixed_first (K:=K) fun t => h _ (U.add_mem (U.smul_mem t hv) hw)

#print axioms Socle.strip_powers
end KiwiLean.R420
