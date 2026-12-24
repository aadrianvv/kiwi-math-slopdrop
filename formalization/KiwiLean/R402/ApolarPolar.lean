module

public import KiwiLean.R401.ApolarTrace
public import Mathlib.RingTheory.Ideal.Colon

@[expose] public section

/-!
# R402 §1: the polar is the genuine colon quotient

This is an actual reuse of the R401 apolar functional and homogeneous
annihilator. The polar functional is obtained by precomposing with
multiplication by the hyperplane form. No generic-plane or jet assertion
is used.
-/

namespace KiwiLean.R402.ApolarPolar

open Module MvPolynomial
open KiwiLean.R401.ApolarTrace

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

variable {K σ : Type*} [Field K]

/-- The genuine polynomial-ring colon by the principal ideal (L). -/
def colonByLinear (I : Ideal (MvPolynomial σ K)) (L : H σ K 1) : Ideal (MvPolynomial σ K) :=
  I.colon (Ideal.span { (L : MvPolynomial σ K) })

theorem mem_colonByLinear (I : Ideal (MvPolynomial σ K)) (L : H σ K 1) (p : MvPolynomial σ K) :
    p ∈ colonByLinear I L ↔ (L : MvPolynomial σ K)*p ∈ I := by
  rw [colonByLinear, Ideal.mem_colon_span_singleton, mul_comm p (L : MvPolynomial σ K)]

/-- The degree-(e−1) polar trace is the original trace of L times a test. -/
def polarTop {e : ℕ} (top : H σ K e →ₗ[K] K) (L : H σ K 1) : H σ K (e-1) →ₗ[K] K :=
  (extendTop top).comp ((LinearMap.mulLeft K (L : MvPolynomial σ K)).domRestrict (H σ K (e-1)))

/-- Extending the polar trace by zero agrees with composing the already
extended original trace with multiplication by L on every polynomial. -/
theorem extendTop_polarTop_apply {e : ℕ} (positive : 0 < e) (top : H σ K e →ₗ[K] K)
    (L : H σ K 1) (p : MvPolynomial σ K) :
    extendTop (polarTop top L) p = extendTop top ((L : MvPolynomial σ K)*p) := by
  classical
  have comp := topTrace_mul_homogeneous top L.property p
  rw [ite_eq_left (by omega : 1 ≤ e)] at comp
  exact comp.symm

theorem apolarIdeal_polarTop_eq_colon {e : ℕ} (positive : 0 < e)
    (top : H σ K e →ₗ[K] K) (L : H σ K 1) :
    apolarIdeal (polarTop top L) = colonByLinear (apolarIdeal top) L := by
  ext p
  rw [mem_colonByLinear]
  change (∀ q, extendTop (polarTop top L) (p*q) = 0) ↔
    (∀ q, extendTop top (((L : MvPolynomial σ K)*p)*q) = 0)
  simp only [extendTop_polarTop_apply positive, mul_assoc]

/-- The polar's degree-(e−1) functional is nonzero whenever the linear
form is nonzero in the original quotient. -/
theorem polarTop_ne_zero {e : ℕ} (top : H σ K e →ₗ[K] K) (L : H σ K 1)
    (nonzero : (L : MvPolynomial σ K) ∉ apolarIdeal top) : polarTop top L ≠ 0 := by
  intro vanishes
  apply nonzero
  apply (apolar_mem_iff_complement top L.property).mpr
  intro q
  have eq := DFunLike.congr_fun vanishes q
  exact eq

theorem colonByLinear_apolar_homogeneous {e : ℕ} (positive : 0 < e)
    (top : H σ K e →ₗ[K] K) (L : H σ K 1) :
    (colonByLinear (apolarIdeal top) L).IsHomogeneous (H σ K) := by
  rw [← apolarIdeal_polarTop_eq_colon positive]
  exact apolarIdeal_homogeneous _

end

end KiwiLean.R402.ApolarPolar
