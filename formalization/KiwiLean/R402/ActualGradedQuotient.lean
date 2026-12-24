module

public import KiwiLean.R402.RegularLinearGradedReduction
public import Mathlib.RingTheory.Regular.RegularSequence

@[expose] public section

/-!
# The actual grading on a homogeneous quotient

Quotient classes inherit the grade projections because the ideal is
homogeneous. These projections recover every coordinate of a sum of
homogeneous classes, proving internal directness as well as spanning.
-/

set_option autoImplicit false

namespace KiwiLean.R402.ActualGradedQuotient

open RegularLinearGradedReduction
open scoped DirectSum BigOperators

noncomputable section

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]
variable (G : ℕ → Submodule K A) [GradedAlgebra G]

/-- The coordinate in degree n of an actual quotient class. -/
def residueComponent (I : Ideal A) (homogeneous : I.IsHomogeneous G) (n : ℕ) :
    (A ⧸ I) →ₗ[K] quotientDegree G I n := by
  let q := (Ideal.Quotient.mkₐ K I).toLinearMap
  refine q.liftOfSurjective (show Function.Surjective q from Ideal.Quotient.mk_surjective)
    ⟨(gradeQuotient G I n).comp ((DirectSum.component K ℕ (fun i ↦ G i) n).comp
      (DirectSum.decomposeLinearEquiv G).toLinearMap), ?_⟩
  intro a ha
  apply LinearMap.mem_ker.mpr
  apply Subtype.ext
  change Ideal.Quotient.mk I (DirectSum.decompose G a n : A) = 0
  exact Ideal.Quotient.eq_zero_iff_mem.mpr
    (homogeneous n (Ideal.Quotient.eq_zero_iff_mem.mp (LinearMap.mem_ker.mp ha)))

@[simp] theorem residueComponent_mk (I : Ideal A) (homogeneous : I.IsHomogeneous G)
    (n : ℕ) (a : A) :
    residueComponent G I homogeneous n (Ideal.Quotient.mk I a) =
      gradeQuotient G I n (DirectSum.decompose G a n) := by
  unfold residueComponent
  let q := (Ideal.Quotient.mkₐ K I).toLinearMap
  change (q.liftOfSurjective (show Function.Surjective q from Ideal.Quotient.mk_surjective)
    ⟨_, _⟩) (q a) = _
  rw [LinearMap.equivOfSurjective_apply]
  rfl

private theorem component_on_homogeneous (I : Ideal A) (homogeneous : I.IsHomogeneous G)
    {n j : ℕ} (b : quotientDegree G I j) :
    residueComponent G I homogeneous n b =
      DirectSum.component K ℕ (fun i ↦ quotientDegree G I i) n
        (DirectSum.lof K ℕ (fun i ↦ quotientDegree G I i) j b) := by
  obtain ⟨a, ha, hab⟩ := b.property
  change Ideal.Quotient.mk I a = b.val at hab
  apply Subtype.ext
  rw [← hab, residueComponent_mk]
  by_cases same : n = j
  · subst j
    rw [DirectSum.component.lof_self]
    change Ideal.Quotient.mk I (DirectSum.decompose G a n : A) = b.val
    rw [DirectSum.decompose_of_mem_same G ha, hab]
  · rw [DirectSum.component.of, dite_eq_right (Ne.symm same)]
    change Ideal.Quotient.mk I (DirectSum.decompose G a n : A) = 0
    rw [DirectSum.decompose_of_mem_ne G ha (Ne.symm same), map_zero]

/-- Images of the original graded pieces form an internal direct sum
in the literal homogeneous quotient. -/
theorem residueGrading_isInternal (I : Ideal A) (homogeneous : I.IsHomogeneous G) :
    DirectSum.IsInternal (quotientDegree G I) := by
  classical
  let Q := quotientDegree G I
  let sum := DirectSum.coeLinearMap Q
  have coordinate (n : ℕ) :
      (residueComponent G I homogeneous n).comp sum = DirectSum.component K ℕ (fun i ↦ Q i) n := by
    apply DirectSum.linearMap_ext
    intro j
    apply LinearMap.ext
    intro b
    simp only [LinearMap.comp_apply, sum, DirectSum.coeLinearMap_lof]
    exact component_on_homogeneous G I homogeneous b
  change Function.Bijective sum
  refine ⟨?_, ?_⟩
  · intro x y h
    apply DirectSum.ext_component K
    intro n
    rw [← coordinate n, LinearMap.comp_apply, LinearMap.comp_apply, h]
  · rintro z
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    refine ⟨∑ i ∈ (DirectSum.decompose G a).support,
      DirectSum.lof K ℕ (fun i ↦ Q i) i (gradeQuotient G I i (DirectSum.decompose G a i)), ?_⟩
    simp only [map_sum, sum, DirectSum.coeLinearMap_lof]
    change (∑ i ∈ (DirectSum.decompose G a).support,
      Ideal.Quotient.mk I (DirectSum.decompose G a i : A)) = _
    rw [← map_sum, DirectSum.sum_support_decompose]

theorem residueGradedMonoid (I : Ideal A) : SetLike.GradedMonoid (quotientDegree G I) where
  one_mem := ⟨1, SetLike.GradedOne.one_mem, map_one (Ideal.Quotient.mk I)⟩
  mul_mem := by
    rintro n j _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, SetLike.GradedMul.mul_mem ha hb, map_mul (Ideal.Quotient.mk I) a b⟩

/-- The actual homogeneous quotient, equipped with its actual image grading. -/
@[instance_reducible] def residueGradedAlgebra (I : Ideal A) (homogeneous : I.IsHomogeneous G) :
    GradedAlgebra (quotientDegree G I) :=
  letI := residueGradedMonoid G I
  (residueGrading_isInternal G I homogeneous).gradedAlgebra

/-- The parameter ideal is homogeneous because the actual supplied
generators all have degree one. -/
theorem ofList_homogeneous (xs : List A) (linear : ∀ x ∈ xs, x ∈ G 1) :
    (Ideal.ofList xs).IsHomogeneous G := by
  change (Ideal.span {x : A | x ∈ xs}).IsHomogeneous G
  apply Ideal.homogeneous_span
  intro x hx
  exact ⟨1, linear x hx⟩

end

end KiwiLean.R402.ActualGradedQuotient
