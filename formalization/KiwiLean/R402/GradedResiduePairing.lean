module

public import KiwiLean.R402.RegularLinearGradedReduction
public import KiwiLean.R401.PencilCost
public import Mathlib.LinearAlgebra.Dual.Lemmas

public section

/-!
# Complementary degrees in a residue Frobenius pairing

The degree support of the trace and global separation force
complementary-degree separation, a one-dimensional top, and
vanishing in all higher degrees of the literal graded quotient.
We use the original homogeneous decomposition of a representative
instead of assuming these assertions about the quotient.
-/

set_option autoImplicit false

namespace KiwiLean.R402.GradedResiduePairing

open Module
open R401.PencilCost
open RegularLinearGradedReduction

noncomputable section

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]
variable (G : ℕ → Submodule K A) [GradedAlgebra G]
variable (I : Ideal A)

private theorem image_mul {n j : ℕ} {x y : A ⧸ I}
    (hx : x ∈ quotientDegree G I n) (hy : y ∈ quotientDegree G I j) :
    x * y ∈ quotientDegree G I (n + j) := by
  obtain ⟨a, ha, hax⟩ := hx
  obtain ⟨b, hb, hby⟩ := hy
  refine ⟨a * b, SetLike.GradedMul.mul_mem ha hb, ?_⟩
  change Ideal.Quotient.mk I (a * b) = x * y
  rw [map_mul, show Ideal.Quotient.mk I a = x from hax,
    show Ideal.Quotient.mk I b = y from hby]

variable {d : ℕ} (trace : (A ⧸ I) →ₗ[K] K)
variable (support : ∀ n, n ≠ d → ∀ x ∈ quotientDegree G I n, trace x = 0)
variable (separates : ∀ x : A ⧸ I, x ≠ 0 → ∃ y, trace (x * y) ≠ 0)

include support separates

/-- Every nonzero homogeneous class has a detecting partner in the
complementary degree. This also precludes degrees above d. -/
theorem complementary_witness {n : ℕ} {x : A ⧸ I}
    (hx : x ∈ quotientDegree G I n) (nonzero : x ≠ 0) :
    ∃ j : ℕ, n + j = d ∧ ∃ y ∈ quotientDegree G I j, trace (x * y) ≠ 0 := by
  classical
  obtain ⟨y, hxy⟩ := separates x nonzero
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
  let degrees := (DirectSum.decompose G a).support
  let part (j : ℕ) : A ⧸ I := Ideal.Quotient.mk I (DirectSum.decompose G a j : A)
  have part_mem (j : ℕ) : part j ∈ quotientDegree G I j :=
    ⟨_, (DirectSum.decompose G a j).property, rfl⟩
  have sum_eq : (∑ j ∈ degrees, part j) = Ideal.Quotient.mk I a := by
    change (∑ j ∈ degrees, Ideal.Quotient.mk I (DirectSum.decompose G a j : A)) =
      Ideal.Quotient.mk I a
    rw [← map_sum, DirectSum.sum_support_decompose]
  by_contra no
  apply hxy
  rw [← sum_eq, Finset.mul_sum, map_sum]
  apply Finset.sum_eq_zero
  intro j _
  by_cases degree : n + j = d
  · by_contra notzero
    exact no ⟨j, degree, part j, part_mem j, notzero⟩
  · exact support _ degree _ (image_mul G I hx (part_mem j))

theorem complementary_perfect :
    ∀ n ≤ d, Set.InjOn
      (traceDual (quotientDegree G I (d-n)) trace)
      (quotientDegree G I n : Set (A ⧸ I)) := by
  intro n _ x hx y hy same
  by_contra different
  have hsub : x - y ∈ quotientDegree G I n := (quotientDegree G I n).sub_mem hx hy
  obtain ⟨j, degree, z, hz, nz⟩ :=
    complementary_witness G I trace support separates hsub (sub_ne_zero.mpr different)
  have index : j = d - n := by omega
  subst j
  have sameAt := congrArg (fun f : Module.Dual K (quotientDegree G I (d-n)) => f ⟨z, hz⟩) same
  change trace (x * z) = trace (y * z) at sameAt
  apply nz
  rw [sub_mul, map_sub, sameAt, sub_self]

theorem above_top_is_zero {n : ℕ} (above : d < n) : quotientDegree G I n = ⊥ := by
  apply le_antisymm _ bot_le
  intro x hx
  apply (Submodule.mem_bot K).mpr
  by_contra nonzero
  obtain ⟨j, h, _⟩ := complementary_witness G I trace support separates hx nonzero
  omega

variable [FiniteDimensional K (A ⧸ I)] [Nontrivial (A ⧸ I)] [Module.Finite K (G 0)]

/-- The degree-d piece is in duality with the connected degree-zero
piece. Nondegeneracy on the unit proves that it is nonzero. -/
theorem top_dimension (connected : finrank K (G 0) = 1) :
    finrank K (quotientDegree G I d) = 1 := by
  let f := (traceDual (quotientDegree G I 0) trace).domRestrict (quotientDegree G I d)
  have injective : Function.Injective f := by
    intro u v huv
    apply Subtype.ext
    have perfect := complementary_perfect G I trace support separates d le_rfl
    rw [Nat.sub_self] at perfect
    exact perfect u.property v.property huv
  have upper : finrank K (quotientDegree G I d) ≤ 1 := by
    have paired := LinearMap.finrank_le_finrank_of_injective injective
    rw [Subspace.dual_finrank_eq] at paired
    exact paired.trans (connected ▸ Submodule.finrank_map_le
      (Ideal.Quotient.mkₐ K I).toLinearMap (G 0))
  have oneGrade : (1 : A ⧸ I) ∈ quotientDegree G I 0 :=
    ⟨1, SetLike.GradedOne.one_mem, map_one (Ideal.Quotient.mk I)⟩
  obtain ⟨j, degree, y, hy, nz⟩ :=
    complementary_witness G I trace support separates oneGrade one_ne_zero
  have index : j = d := by omega
  subst j
  have lower : 0 < finrank K (quotientDegree G I d) := by
    apply Module.finrank_pos_iff_exists_ne_zero.mpr
    refine ⟨⟨y, hy⟩, ?_⟩
    intro yz
    have yzero : y = 0 := congrArg Subtype.val yz
    apply nz
    rw [yzero, mul_zero, map_zero]
  omega

end

end KiwiLean.R402.GradedResiduePairing
