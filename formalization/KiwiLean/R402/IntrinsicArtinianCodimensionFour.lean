import KiwiLean.R402.GradedSocleTrace
import KiwiLean.R402.CodimensionFourUnimodality
import Mathlib.RingTheory.GradedAlgebra.RingHom
import Mathlib.RingTheory.Jacobson.Artinian

/-!
# Intrinsic Artinian R402 in four variables

A literal graded quotient of the four-variable polynomial ring is
generated in degree one and its first graded piece has dimension at
most four, even when there are linear relations. An actual Artinian
self-injective quotient has its own perfect homogeneous socle trace.
This supplies the input of the codimension-four theorem without
asking the caller to select an inverse system or assume any pairing.
-/

set_option autoImplicit false

namespace KiwiLean.R402.IntrinsicArtinianCodimensionFour

open Module
open R401.PencilCost R401.PencilNecessity
open ConnectedGradedArtinian GradedSocleTrace CodimensionFourUnimodality
open scoped BigOperators

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]
variable (G : ℕ → Submodule K A) [GradedAlgebra G]

/-- A surjective graded polynomial presentation is surjective on
each actual piece. Read the component of a preimage in the
matching degree. -/
theorem graded_piece_image_eq {ι : Type*}
    (f : MvPolynomial ι K →ₐ[K] A) (surjective : Function.Surjective f)
    (preserves : ∀ n p, p.IsHomogeneous n → f p ∈ G n) (n : ℕ) :
    (MvPolynomial.homogeneousSubmodule ι K n).map f.toLinearMap = G n := by
  let H := MvPolynomial.homogeneousSubmodule ι K
  let φ : H →+*ᵍ G :=
    { toRingHom := f.toRingHom
      map_mem := by
        intro i p hp
        exact preserves i p hp }
  apply le_antisymm
  · rintro _ ⟨p, hp, rfl⟩
    exact preserves n p hp
  · intro a ha
    obtain ⟨p, rfl⟩ := surjective a
    refine ⟨(DirectSum.decompose H p n : MvPolynomial ι K),
      (DirectSum.decompose H p n).property, ?_⟩
    change φ (DirectSum.decompose H p n : MvPolynomial ι K) = φ p
    rw [φ.map_directSumDecompose]
    exact DirectSum.decompose_of_mem_same G ha

/-- Generation in degree one and the four-dimensional degree-one
bound follow from the actual quotient presentation. -/
theorem generated_and_codim_of_four_variable_quotient
    (f : MvPolynomial (Fin 4) K →ₐ[K] A) (surjective : Function.Surjective f)
    (preserves : ∀ n p, p.IsHomogeneous n → f p ∈ G n) :
    (∀ n, G 1 ^ n = G n) ∧ finrank K (G 1) ≤ 4 := by
  let H := MvPolynomial.homogeneousSubmodule (Fin 4) K
  have image (n : ℕ) : (H n).map f.toLinearMap = G n :=
    graded_piece_image_eq G f surjective preserves n
  constructor
  · intro n
    rw [← image 1, ← Submodule.map_pow, MvPolynomial.homogeneousSubmodule_one_pow, image]
  · let : Module.Finite K (H 1) := (Submodule.fg_iff_finiteDimensional (H 1)).mp (by
      change (MvPolynomial.homogeneousSubmodule (Fin 4) K 1).FG
      rw [MvPolynomial.homogeneousSubmodule_one_eq_span_X]
      exact Submodule.fg_span (Set.finite_range _))
    rw [← image 1]
    exact (Submodule.finrank_map_le f.toLinearMap (H 1)).trans (by
      change finrank K (MvPolynomial.homogeneousSubmodule (Fin 4) K 1) ≤ 4
      rw [MvPolynomial.homogeneousSubmodule_one_eq_span_X]
      change Set.finrank K (Set.range (MvPolynomial.X : Fin 4 → MvPolynomial (Fin 4) K)) ≤ 4
      simpa only [Fintype.card_fin] using (finrank_range_le_card (R := K)
        (MvPolynomial.X : Fin 4 → MvPolynomial (Fin 4) K)))

/-- A perfect multiplication trace supported in one degree gives
the required injective dual pairing at every complementary degree. -/
theorem graded_trace_complementary_perfect {d : ℕ} (τ : A →ₗ[K] K)
    (supported : ∀ n, n ≠ d → ∀ a ∈ G n, τ a = 0)
    (perfect : Function.Surjective (FrobeniusReduction.relativePairing τ)) :
    ∀ n ≤ d, Set.InjOn (traceDual (G (d-n)) τ) (G n : Set A) := by
  classical
  intro n within x hx y hy readout
  by_contra ne
  let a := x - y
  have ha : a ∈ G n := (G n).sub_mem hx hy
  obtain ⟨f, detects⟩ := Module.Projective.exists_dual_ne_zero K (sub_ne_zero.mpr ne)
  obtain ⟨b, pairs⟩ := perfect f
  have nz : τ (a * b) ≠ 0 := by
    rw [mul_comm, ← FrobeniusReduction.relativePairing_apply, pairs]
    exact detects
  let z := DirectSum.decompose G b (d-n)
  have atComplement : τ (a * z.val) ≠ 0 := by
    intro zero
    apply nz
    rw [← DirectSum.sum_support_decompose G b, Finset.mul_sum, map_sum]
    apply Finset.sum_eq_zero
    intro j _
    by_cases degree : n + j = d
    · have eq : j = d - n := by omega
      subst j
      exact zero
    · exact supported _ degree _ (SetLike.GradedMul.mul_mem ha
        (DirectSum.decompose G b j).property)
  apply atComplement
  have same := congrArg (fun f : Module.Dual K (G (d-n)) ↦ f z) readout
  change τ (x * z.val) = τ (y * z.val) at same
  change τ ((x-y) * z.val) = 0
  rw [sub_mul, map_sub, same, sub_self]

/-- The exact finite Hilbert function shape on the actual algebra. -/
def HilbertUnimodalAt (d : ℕ) : Prop :=
  finrank K (G d) = 1 ∧
  (∀ i j, i ≤ j → j ≤ d/2 → finrank K (G i) ≤ finrank K (G j)) ∧
  (∀ i j, d/2 ≤ i → i ≤ j → j ≤ d → finrank K (G j) ≤ finrank K (G i)) ∧
  (∀ n, d < n → G n = ⊥)

variable [CharZero K] [Nontrivial A]
variable [CategoryTheory.HasInjectiveDimensionLE (ModuleCat.of A A) 0]

/-- R402 for an intrinsic self-injective standard graded Artinian
algebra, using only the dimension bound on its actual first piece. -/
theorem graded_artinian_hilbert_unimodal [FiniteDimensional K A]
    (generated : ∀ n, G 1 ^ n = G n) (embedding : finrank K (G 1) ≤ 4) :
    ∃ d, HilbertUnimodalAt G d := by
  have connected : finrank K (G 0) = 1 := by
    rw [← generated 0, pow_zero, Submodule.one_eq_span]
    exact finrank_span_singleton one_ne_zero
  let : IsLocalRing A := isLocalRing_of_connected G connected
  let ε := gradedAugmentation G connected
  obtain ⟨socleOne, _⟩ :=
    IntrinsicArtinianGorenstein.specialFiber_of_injectiveDimensionLE_zero ε
  obtain ⟨d, τ, top, above, support, perfect⟩ :=
    exists_homogeneous_perfect_trace G connected socleOne
  let S : GradedSource K A d :=
    { piece := G
      piece_mul := fun i j ↦ Submodule.mul_le.mpr
        (fun _ hi _ hj ↦ SetLike.GradedMul.mul_mem hi hj)
      generated := generated
      top_dimension := top
      trace := τ
      perfect := graded_trace_complementary_perfect G τ support perfect }
  obtain ⟨increases, decreases⟩ := graded_source_hilbert_unimodal S embedding
  exact ⟨d, top, increases, decreases, above⟩

/-- Original Artinian entry point: a genuine graded quotient of the
four-variable polynomial ring, with zero injective dimension of its
regular module. Finiteness is deduced from the Artinian and quotient
hypotheses, and no presentation or pairing assumptions are hidden. -/
theorem four_variable_quotient_hilbert_unimodal [IsArtinianRing A]
    (f : MvPolynomial (Fin 4) K →ₐ[K] A) (surjective : Function.Surjective f)
    (preserves : ∀ n p, p.IsHomogeneous n → f p ∈ G n) :
    ∃ d, HilbertUnimodalAt G d := by
  let : Algebra.FiniteType K A := Algebra.FiniteType.of_surjective f surjective
  let : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  let : FiniteDimensional K A := (Module.finite_iff_krullDimLE_zero K A).mpr
    (isArtinianRing_iff_krullDimLE_zero.mp inferInstance)
  obtain ⟨generated, embedding⟩ := generated_and_codim_of_four_variable_quotient G f surjective preserves
  exact graded_artinian_hilbert_unimodal G generated embedding

/-- Literal homogeneous ideal quotient form of the Artinian headline. -/
theorem homogeneous_idealQuotient_hilbert_unimodal
    (I : Ideal (MvPolynomial (Fin 4) K))
    (homogeneous : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin 4) K))
    [IsArtinianRing (MvPolynomial (Fin 4) K ⧸ I)]
    [Nontrivial (MvPolynomial (Fin 4) K ⧸ I)]
    [CategoryTheory.HasInjectiveDimensionLE
      (ModuleCat.of (MvPolynomial (Fin 4) K ⧸ I) (MvPolynomial (Fin 4) K ⧸ I)) 0] :
    ∃ d, HilbertUnimodalAt
      (RegularLinearGradedReduction.quotientDegree (MvPolynomial.homogeneousSubmodule (Fin 4) K) I) d := by
  let H := MvPolynomial.homogeneousSubmodule (Fin 4) K
  let QG := RegularLinearGradedReduction.quotientDegree H I
  let : GradedAlgebra QG := ActualGradedQuotient.residueGradedAlgebra H I homogeneous
  exact four_variable_quotient_hilbert_unimodal QG (Ideal.Quotient.mkₐ K I)
    Ideal.Quotient.mk_surjective (fun _ p hp ↦ ⟨p, hp, rfl⟩)

end

end KiwiLean.R402.IntrinsicArtinianCodimensionFour
