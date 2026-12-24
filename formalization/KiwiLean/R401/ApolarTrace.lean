module

public import KiwiLean.R401.InverseSystemQuotient

@[expose] public section

/-!
# R401: the algebra paired by an inverse form

A homogeneous degree-d trace on the polynomial ring defines the actual
apolar ideal: a polynomial is in the ideal if all products have zero
trace. Homogeneity and the exact degreewise quotient rank are proved by
reducing the test to the single complementary homogeneous degree.
-/

namespace KiwiLean.R401.ApolarTrace

open Module MvPolynomial

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

variable {K σ : Type*} [Field K]

abbrev H (σ K : Type*) [Field K] (r : ℕ) := MvPolynomial.homogeneousSubmodule σ K r

/-- Extend the top trace by zero outside its chosen homogeneous degree. -/
def extendTop {d : ℕ} (top : H σ K d →ₗ[K] K) : MvPolynomial σ K →ₗ[K] K :=
  top.comp ((MvPolynomial.homogeneousComponent d).codRestrict _ (fun p =>
    MvPolynomial.homogeneousComponent_mem d p))

theorem topTrace_mul_homogeneous {d l : ℕ} (top : H σ K d →ₗ[K] K)
    {p : MvPolynomial σ K} (pDegree : p ∈ H σ K l) (q : MvPolynomial σ K) :
    extendTop top (p*q) =
      if l ≤ d then extendTop top (p * MvPolynomial.homogeneousComponent (d-l) q) else 0 := by
  classical
  have hc (b : MvPolynomial σ K) :
      MvPolynomial.homogeneousComponent d (p*b) =
        if l ≤ d then p * MvPolynomial.homogeneousComponent (d-l) b else 0 := by
    simpa only [KiwiLean.R401.InverseSystemQuotient.decompose_eq_component] using
      (DirectSum.coe_decompose_mul_of_left_mem (H σ K) (b := b) d pDegree)
  by_cases before : l ≤ d
  · rw [ite_eq_left before]
    apply congrArg top
    apply Subtype.ext
    change MvPolynomial.homogeneousComponent d (p*q) =
      MvPolynomial.homogeneousComponent d (p * MvPolynomial.homogeneousComponent (d-l) q)
    rw [hc, hc, ite_eq_left before, ite_eq_left before]
    rw [MvPolynomial.homogeneousComponent_eq_self (MvPolynomial.homogeneousComponent_isHomogeneous _ _)]
  · rw [ite_eq_right before, ← map_zero top]
    apply congrArg top
    apply Subtype.ext
    exact (hc q).trans (ite_eq_right before)

/-- The ordinary functional annihilator, an actual ideal of the polynomial ring. -/
def apolarIdeal {d : ℕ} (top : H σ K d →ₗ[K] K) : Ideal (MvPolynomial σ K) where
  carrier := {p | ∀ q, extendTop top (p*q) = 0}
  zero_mem' := by intro q; rw [zero_mul, map_zero]
  add_mem' := by
    rintro p r hp hr q
    rw [add_mul, map_add, hp q, hr q, add_zero]
  smul_mem' := by
    rintro a p hp q
    change extendTop top (a*p*q) = 0
    rw [show a*p*q=p*(a*q) by ac_rfl]
    exact hp _

theorem apolarIdeal_homogeneous {d : ℕ} (top : H σ K d →ₗ[K] K) :
    (apolarIdeal top).IsHomogeneous (H σ K) := by
  intro l p hp
  rw [KiwiLean.R401.InverseSystemQuotient.decompose_eq_component]
  intro q
  have pd := MvPolynomial.homogeneousComponent_mem l p
  rw [topTrace_mul_homogeneous top pd]
  by_cases h : l ≤ d
  · rw [ite_eq_left h, mul_comm]
    have qd := MvPolynomial.homogeneousComponent_mem (d-l) q
    have rel := topTrace_mul_homogeneous top qd p
    rw [ite_eq_left (Nat.sub_le _ _), show d-(d-l)=l by omega] at rel
    rw [← rel, mul_comm]
    exact hp _
  · exact ite_eq_right h

/-- For a degree-r operator, all tests reduce to degree d−r.
Every degree above d lies in the annihilator. -/
theorem apolar_mem_iff_complement {d r : ℕ} (top : H σ K d →ₗ[K] K)
    {p : MvPolynomial σ K} (pDegree : p ∈ H σ K r) :
    p ∈ apolarIdeal top ↔ ∀ q : H σ K (d-r), extendTop top (p*q) = 0 := by
  constructor
  · intro hp q; exact hp _
  · intro test q
    rw [topTrace_mul_homogeneous top pDegree]
    by_cases hr : r ≤ d
    · rw [ite_eq_left hr]
      exact test ⟨_,MvPolynomial.homogeneousComponent_mem _ _⟩
    · exact ite_eq_right hr

theorem homogeneous_above_mem_apolar {d r : ℕ} (top : H σ K d →ₗ[K] K)
    {p : MvPolynomial σ K} (pDegree : p ∈ H σ K r) (above : d < r) : p ∈ apolarIdeal top := by
  intro q
  rw [topTrace_mul_homogeneous top pDegree, ite_eq_right (not_le_of_gt above)]

/-- The actual degree pairing underlying apolarity. -/
def degreePairing {d : ℕ} (top : H σ K d →ₗ[K] K) (r : ℕ) :
    H σ K r →ₗ[K] Module.Dual K (H σ K (d-r)) :=
  (PencilCost.traceDual (H σ K (d-r)) (extendTop top)).domRestrict (H σ K r)

theorem degreePairing_ker {d : ℕ} (top : H σ K d →ₗ[K] K) (r : ℕ) :
    (degreePairing top r).ker = ((apolarIdeal top).restrictScalars K).comap (H σ K r).subtype := by
  ext p
  rw [LinearMap.mem_ker]
  change (degreePairing top r) p = 0 ↔ (p : MvPolynomial σ K) ∈ apolarIdeal top
  rw [apolar_mem_iff_complement top p.property]
  constructor
  · intro hp q
    exact DFunLike.congr_fun hp q
  · intro h
    exact LinearMap.ext h

/-- The true homogeneous degree of the apolar quotient has the rank
of the exact bilinear contraction pairing. -/
theorem apolar_quotientPiece_finrank {d : ℕ} (top : H σ K d →ₗ[K] K) (r : ℕ) :
    finrank K (InverseSystemQuotient.quotientPiece (apolarIdeal top) r) =
      finrank K (degreePairing top r).range := by
  change finrank K (_ ⧸ ((apolarIdeal top).restrictScalars K).comap (H σ K r).subtype) = _
  rw [← degreePairing_ker]
  exact (degreePairing top r).quotKerEquivRange.finrank_eq

end

end KiwiLean.R401.ApolarTrace
