module

public import KiwiLean.S0410.PolynomialBasis

@[expose] public section

namespace KiwiLean.S0410.VectorApolar

open Module MvPolynomial KiwiLean.S0410.PolynomialBasis

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

variable {K σ V : Type*} [Field K] [Fintype σ] [AddCommGroup V] [Module K V]

def extendTop {d : ℕ} (top : H σ K d →ₗ[K] V) : MvPolynomial σ K →ₗ[K] V :=
  top.comp ((MvPolynomial.homogeneousComponent d).codRestrict _ (fun p =>
    MvPolynomial.homogeneousComponent_mem d p))

theorem traceFromValues_mul_basis {d r : ℕ} (within : r ≤ d)
    (values : Exponent σ d → V) (a : Exponent σ r) (b : Exponent σ (d-r)) :
    extendTop (traceFromValues values)
      ((↑(homogeneousBasis (K:=K) r a) : MvPolynomial σ K) *
        (↑(homogeneousBasis (K:=K) (d-r) b) : MvPolynomial σ K)) =
      values (exponentSum within a b) := by
  let c := exponentSum within a b
  rw [homogeneousBasis_apply, homogeneousBasis_apply, MvPolynomial.monomial_mul_monomial,
    one_mul, ← exponentFinsupp_sum within a b, ← homogeneousBasis_apply]
  have fixed : (MvPolynomial.homogeneousComponent d
      (↑(homogeneousBasis (K:=K) d c) : MvPolynomial σ K)) =
      (↑(homogeneousBasis (K:=K) d c) : MvPolynomial σ K) :=
    MvPolynomial.homogeneousComponent_eq_self (homogeneousBasis d c).property
  unfold extendTop
  rw [LinearMap.comp_apply]
  have equal : (MvPolynomial.homogeneousComponent d).codRestrict (H σ K d)
      (MvPolynomial.homogeneousComponent_mem d) (↑(homogeneousBasis (K:=K) d c) : MvPolynomial σ K) =
      homogeneousBasis d c := Subtype.ext fixed
  rw [equal]
  exact traceFromValues_on_basis values c

omit [Fintype σ] in
theorem topTrace_mul_homogeneous {d l : ℕ} (top : H σ K d →ₗ[K] V)
    {p : MvPolynomial σ K} (pDegree : p ∈ H σ K l) (q : MvPolynomial σ K) :
    extendTop top (p*q) =
      if l ≤ d then extendTop top (p * MvPolynomial.homogeneousComponent (d-l) q) else 0 := by
  classical
    have hc (b : MvPolynomial σ K) :
        MvPolynomial.homogeneousComponent d (p*b) =
          if l ≤ d then p * MvPolynomial.homogeneousComponent (d-l) b else 0 := by
      simpa only [decompose_eq_component] using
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

def apolarIdeal {d : ℕ} (top : H σ K d →ₗ[K] V) : Ideal (MvPolynomial σ K) where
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

omit [Fintype σ] in
theorem apolarIdeal_homogeneous {d : ℕ} (top : H σ K d →ₗ[K] V) :
    (apolarIdeal top).IsHomogeneous (H σ K) := by
  intro l p hp
  rw [decompose_eq_component]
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

omit [Fintype σ] in
theorem apolar_mem_iff_complement {d r : ℕ} (top : H σ K d →ₗ[K] V)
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

omit [Fintype σ] in
theorem homogeneous_above_mem_apolar {d r : ℕ} (top : H σ K d →ₗ[K] V)
    {p : MvPolynomial σ K} (pDegree : p ∈ H σ K r) (above : d < r) :
    p ∈ apolarIdeal top := by
  intro q
  rw [topTrace_mul_homogeneous top pDegree, ite_eq_right (not_le_of_gt above)]

def degreePairing {d : ℕ} (top : H σ K d →ₗ[K] V) (r : ℕ) :
    H σ K r →ₗ[K] (H σ K (d-r) →ₗ[K] V) where
  toFun p :=
    { toFun := fun q => extendTop top ((p : MvPolynomial σ K) * (q : MvPolynomial σ K))
      map_add' := by
        intro x y
        change extendTop top ((p : MvPolynomial σ K) *
          ((x : MvPolynomial σ K) + (y : MvPolynomial σ K))) = _
        rw [mul_add, map_add]
      map_smul' := by
        intro c x
        change extendTop top ((p : MvPolynomial σ K) * (c • (x : MvPolynomial σ K))) = _
        rw [mul_smul_comm, map_smul]
        rfl }
  map_add' := by intro p q; ext x; simp [add_mul]
  map_smul' := by intro c p; ext x; simp

omit [Fintype σ] in
theorem degreePairing_ker {d : ℕ} (top : H σ K d →ₗ[K] V) (r : ℕ) :
    (degreePairing top r).ker = ((apolarIdeal top).restrictScalars K).comap (H σ K r).subtype := by
  ext p
  rw [LinearMap.mem_ker]
  change (degreePairing top r) p = 0 ↔ (p : MvPolynomial σ K) ∈ apolarIdeal top
  rw [apolar_mem_iff_complement top p.property]
  constructor
  · intro hp q
    have hq := DFunLike.congr_fun hp q
    change extendTop top ((p : MvPolynomial σ K) * (q : MvPolynomial σ K)) = 0 at hq
    exact hq
  · intro h
    ext q
    change extendTop top ((p : MvPolynomial σ K) * (q : MvPolynomial σ K)) = 0
    exact h q

omit [Fintype σ] in
theorem quotientPiece_finrank {d : ℕ} (top : H σ K d →ₗ[K] V) (r : ℕ) :
    finrank K (quotientPiece (apolarIdeal top) r) =
      finrank K (degreePairing top r).range := by
  change finrank K (_ ⧸ ((apolarIdeal top).restrictScalars K).comap (H σ K r).subtype) = _
  rw [← degreePairing_ker]
  exact (degreePairing top r).quotKerEquivRange.finrank_eq

end

end KiwiLean.S0410.VectorApolar
