module

public import KiwiLean.R402.FixedSurfaceCutRanks
public import KiwiLean.R401.ApolarTrace
public import Mathlib.Algebra.MvPolynomial.Division
public import Mathlib.RingTheory.Polynomial.UniqueFactorization

@[expose] public section

/-!
# R402 §5: regular graded cuts on a principal hypersurface

A nonzero linear prime not dividing the homogeneous equation gives a
nonzerodivisor on the actual homogeneous quotient, even when that
equation has repeated factors. If multiplication by the linear form
lands in a single grade, take the preceding homogeneous component of
any quotient preimage to obtain homogeneous division.
-/

set_option autoImplicit false

namespace KiwiLean.R402.FixedSurfaceHypersurfaceCut

open MvPolynomial FixedSurfaceCutRanks R401.ApolarTrace
open Finset
open scoped BigOperators

noncomputable section

variable {K σ : Type*} [Field K]

attribute [local instance] MvPolynomial.gradedAlgebra

/-- A homogeneous left factor shifts the actual degree-one projection
by one. This is only about degree projections, not polynomial division. -/
theorem component_succ_linear_mul (L : H σ K 1) (g : MvPolynomial σ K) (n : ℕ) :
    homogeneousComponent (n + 1) (L.val * g) = L.val * homogeneousComponent n g := by
  classical
  have expand : L.val * g =
      ∑ i ∈ range (g.totalDegree + 1), L.val * homogeneousComponent i g := by
    rw [← Finset.mul_sum, sum_homogeneousComponent]
  nth_rw 1 [expand]
  rw [map_sum]
  have graded (i : ℕ) : L.val * homogeneousComponent i g ∈ H σ K (i + 1) :=
    Nat.add_comm _ _ ▸ (show L.val.IsHomogeneous 1 from L.property).mul
      (homogeneousComponent_isHomogeneous i g)
  by_cases h : n ∈ range (g.totalDegree + 1)
  · rw [sum_eq_single n]
    · exact homogeneousComponent_eq_self (graded n)
    · intro i _ hi
      rw [homogeneousComponent_of_mem (graded i), ite_eq_right (by omega)]
    · exact fun miss => (miss h).elim
  · have out : g.totalDegree < n := by
      have outside : ¬ n < g.totalDegree + 1 := fun hn => h (mem_range.mpr hn)
      omega
    rw [homogeneousComponent_eq_zero n g out, mul_zero]
    apply sum_eq_zero
    intro i hi
    rw [homogeneousComponent_of_mem (graded i), ite_eq_right (by
      intro eq
      exact h (by rwa [Nat.succ.inj eq]))]

theorem component_zero_linear_mul (L : H σ K 1) (g : MvPolynomial σ K) :
    homogeneousComponent 0 (L.val * g) = 0 := by
  have expand : L.val * g =
      ∑ i ∈ range (g.totalDegree + 1), L.val * homogeneousComponent i g := by
    rw [← Finset.mul_sum, sum_homogeneousComponent]
  rw [expand, map_sum]
  apply sum_eq_zero
  intro i _
  have graded := (show L.val.IsHomogeneous 1 from L.property).mul
    (homogeneousComponent_isHomogeneous i g)
  rw [homogeneousComponent_of_mem graded, ite_eq_right (by omega)]

/-- The actual ring of a homogeneous principal equation. -/
abbrev RingOf {b : ℕ} (P : H σ K b) :=
  MvPolynomial σ K ⧸ Ideal.span {P.val}

def hypersurfaceMk {b : ℕ} (P : H σ K b) : MvPolynomial σ K →ₐ[K] RingOf P :=
  Ideal.Quotient.mkₐ K (Ideal.span {P.val})

/-- The homogeneous quotient images, extended by zero below degree zero. -/
def hypersurfaceGrade {b : ℕ} (P : H σ K b) (d : ℤ) : Submodule K (RingOf P) :=
  if d < 0 then ⊥ else (H σ K d.toNat).map (hypersurfaceMk P).toLinearMap

theorem hypersurfaceGrade_nonnegative {b : ℕ} (P : H σ K b) (d : ℤ) (hd : 0 ≤ d) :
    hypersurfaceGrade P d = (H σ K d.toNat).map (hypersurfaceMk P).toLinearMap := by
  simp [hypersurfaceGrade, Int.not_lt.mpr hd]

theorem hypersurfaceGrade_negative {b : ℕ} (P : H σ K b) (d : ℤ) (hd : d < 0) :
    hypersurfaceGrade P d = ⊥ := by
  simp [hypersurfaceGrade, hd]

theorem hypersurfaceGrade_finite [Finite σ] {b : ℕ} (P : H σ K b) (d : ℤ) :
    Module.Finite K (hypersurfaceGrade P d) := by
  by_cases hd : d < 0
  · rw [hypersurfaceGrade_negative P d hd]
    infer_instance
  · rw [hypersurfaceGrade_nonnegative P d (Int.not_lt.mp hd)]
    exact Module.Finite.of_fg ((homogeneousSubmodule_fg σ K d.toNat).map _)

private theorem principal_homogeneous {b : ℕ} (P : H σ K b) :
    (Ideal.span {P.val}).IsHomogeneous (homogeneousSubmodule σ K) := by
  apply Ideal.homogeneous_span
  rintro f hf
  obtain rfl := Set.mem_singleton_iff.mp hf
  exact ⟨b, P.property⟩

theorem linear_nonzerodivisor_of_relPrime [Finite σ] {b : ℕ}
    (P : H σ K b) (L : H σ K 1) (relPrime : IsRelPrime P.val L.val) :
    Function.Injective (fun v : RingOf P => hypersurfaceMk P L.val * v) := by
  intro u v equal
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective u
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective v
  change hypersurfaceMk P L.val * hypersurfaceMk P f = hypersurfaceMk P L.val * hypersurfaceMk P g at equal
  have dead : hypersurfaceMk P (L.val * (f - g)) = 0 := by
    rwa [map_mul, map_sub, mul_sub, sub_eq_zero]
  have divisible : P.val ∣ L.val * (f - g) :=
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp dead)
  have solution : hypersurfaceMk P (f - g) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr
      (relPrime.dvd_of_dvd_mul_right (by rwa [mul_comm] at divisible)))
  change hypersurfaceMk P f = hypersurfaceMk P g
  rwa [map_sub, sub_eq_zero] at solution

theorem linear_mul_hypersurfaceGrade {b : ℕ} (P : H σ K b) (L : H σ K 1)
    (d : ℤ) (v : RingOf P) (h : v ∈ hypersurfaceGrade P d) :
    hypersurfaceMk P L.val * v ∈ hypersurfaceGrade P (d + 1) := by
  by_cases hd : d < 0
  · rw [hypersurfaceGrade_negative P d hd] at h
    rw [(Submodule.mem_bot K).mp h, mul_zero]
    exact Submodule.zero_mem _
  · have before : 0 ≤ d := Int.not_lt.mp hd
    have next : 0 ≤ d + 1 := by omega
    have natDegree : (d + 1).toNat = d.toNat + 1 := by omega
    rw [hypersurfaceGrade_nonnegative P d before] at h
    rw [hypersurfaceGrade_nonnegative P (d + 1) next, natDegree]
    obtain ⟨F, hF, rfl⟩ := h
    refine ⟨L.val * F, ?_, map_mul (hypersurfaceMk P) _ _⟩
    exact Nat.add_comm _ _ ▸ (show L.val.IsHomogeneous 1 from L.property).mul hF

/-- Homogeneous division holds for the actual principal quotient. No
primality is needed for this projection argument itself. -/
theorem divide_hypersurfaceGrade {b : ℕ} (P : H σ K b) (L : H σ K 1)
    (d : ℤ) (v : RingOf P) (h : v ∈ hypersurfaceGrade P d)
    (dvd : hypersurfaceMk P L.val ∣ v) :
    ∃ w ∈ hypersurfaceGrade P (d - 1), v = hypersurfaceMk P L.val * w := by
  by_cases hd : d < 0
  · rw [hypersurfaceGrade_negative P d hd] at h
    exact ⟨0, Submodule.zero_mem _, by rw [(Submodule.mem_bot K).mp h, mul_zero]⟩
  have before : 0 ≤ d := Int.not_lt.mp hd
  rw [hypersurfaceGrade_nonnegative P d before] at h
  obtain ⟨F, hF, rfl⟩ := h
  obtain ⟨z, hz⟩ := dvd
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective z
  have dead : hypersurfaceMk P (F - L.val * g) = 0 := by
    rw [map_sub, map_mul, sub_eq_zero]
    exact hz
  have inside := Ideal.Quotient.eq_zero_iff_mem.mp dead
  have homogeneous := homogeneousComponent_mem_of_mem (principal_homogeneous P) inside d.toNat
  rw [map_sub, homogeneousComponent_eq_self hF] at homogeneous
  by_cases zero : d = 0
  · have n0 : d.toNat = 0 := by simp [zero]
    rw [n0, component_zero_linear_mul, sub_zero] at homogeneous
    exact ⟨0, Submodule.zero_mem _, by
      rw [mul_zero]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr homogeneous⟩
  have next : 0 ≤ d - 1 := by omega
  have n : d.toNat = (d - 1).toNat + 1 := by omega
  rw [n, component_succ_linear_mul] at homogeneous
  let w := homogeneousComponent (d - 1).toNat g
  have eq : hypersurfaceMk P (F - L.val * w) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr homogeneous
  refine ⟨hypersurfaceMk P w, ?_, ?_⟩
  · rw [hypersurfaceGrade_nonnegative P (d - 1) next]
    exact ⟨w, homogeneousComponent_mem _ _, rfl⟩
  · rwa [map_sub, map_mul, sub_eq_zero] at eq

/-- The actual regular graded cut from the explicit relative-primality
condition on its homogeneous representatives. -/
def hypersurfaceCutOfRelPrime [Finite σ] {b : ℕ} (P : H σ K b) (L : H σ K 1)
    (relPrime : IsRelPrime P.val L.val) :
    HomogeneousCut (K := K) (hypersurfaceMk P L.val) where
  grade := hypersurfaceGrade P
  finite := hypersurfaceGrade_finite P
  negative := hypersurfaceGrade_negative P
  injective := linear_nonzerodivisor_of_relPrime P L relPrime
  mul_grade := linear_mul_hypersurfaceGrade P L
  divide_grade := divide_hypersurfaceGrade P L

/-- If the degree-one representative is prime, the explicit condition
is just that it does not divide the equation. Repeated factors of P are allowed. -/
def hypersurfaceCut [Finite σ] {b : ℕ} (P : H σ K b) (L : H σ K 1)
    (prime : Prime L.val) (avoids : ¬ L.val ∣ P.val) :
    HomogeneousCut (K := K) (hypersurfaceMk P L.val) :=
  hypersurfaceCutOfRelPrime P L (prime.irreducible.isRelPrime_iff_not_dvd.mpr avoids).symm

/-- In a coordinate chart the forbidden condition is just whether the
equation is divisible by that coordinate; no squarefreeness is needed. -/
def coordinateHypersurfaceCut [Finite σ] {b : ℕ} (P : H σ K b) (i : σ)
    (avoids : ¬ MvPolynomial.X i ∣ P.val) :
    HomogeneousCut (K := K) (hypersurfaceMk P (MvPolynomial.X i)) :=
  hypersurfaceCut P ⟨MvPolynomial.X i, isHomogeneous_X K i⟩ (MvPolynomial.X_prime (i := i)) avoids

end

end KiwiLean.R402.FixedSurfaceHypersurfaceCut
