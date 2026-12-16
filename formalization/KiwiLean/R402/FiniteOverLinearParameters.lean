module

public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Regular.RegularSequence

public section

/-!
# Lifting the finite Artinian reduction

If the quotient by a list of degree-one elements is finite over the
ground field, then the original algebra is finite over the polynomial
algebra that maps its variables to that list. Choose finitely many
lifts, take all their homogeneous components, and use induction on
degree. The parameter ideal contributes only degree-one multiples
of the previous grade after projection.
-/

set_option autoImplicit false

namespace KiwiLean.R402.FiniteOverLinearParameters

open Module

noncomputable section

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]
variable (G : ℕ → Submodule K A) [GradedAlgebra G]

/-- If supplied homogeneous lifts span the residue quotient, then they
already span A over the polynomial parameter algebra. This is the
surjectivity part of the graded lift, without claiming independence. -/
theorem spans_over_parameter_algebra_of_homogeneous_lifts (xs : List A)
    (linear : ∀ x ∈ xs, x ∈ G 1) (S : Set A)
    (homogeneous : ∀ a ∈ S, ∃ n, a ∈ G n)
    (spansQuotient : Submodule.span K ((Ideal.Quotient.mk (Ideal.ofList xs)) '' S) = ⊤) :
    letI : Algebra (MvPolynomial (Fin xs.length) K) A :=
      (MvPolynomial.aeval (R := K) xs.get).toRingHom.toAlgebra
    Submodule.span (MvPolynomial (Fin xs.length) K) S = ⊤ := by
  classical
  let P := MvPolynomial (Fin xs.length) K
  let phi : P →ₐ[K] A := MvPolynomial.aeval xs.get
  let _ : Algebra P A := phi.toRingHom.toAlgebra
  let _ : IsScalarTower K P A := IsScalarTower.of_algHom phi
  let I := Ideal.ofList xs
  let q := Ideal.Quotient.mkₐ K I
  let C : Submodule K A := Submodule.span K S
  let W : Submodule P A := Submodule.span P S
  have included : C ≤ W.restrictScalars K := Submodule.span_le.mpr Submodule.subset_span
  have project_mem (n : ℕ) {a : A} (ha : a ∈ C) : GradedAlgebra.proj G n a ∈ C := by
    refine Submodule.span_induction (p := fun a _ => GradedAlgebra.proj G n a ∈ C) ?_ ?_ ?_ ?_ ha
    · intro a gen
      obtain ⟨j, homog⟩ := homogeneous a gen
      by_cases same : j = n
      · subst n
        rw [GradedAlgebra.proj_apply, DirectSum.decompose_of_mem_same G homog]
        exact Submodule.subset_span gen
      · rw [GradedAlgebra.proj_apply, DirectSum.decompose_of_mem_ne G homog same]
        exact C.zero_mem
    · rw [map_zero]
      exact C.zero_mem
    · intro a b _ _ ha hb
      rw [map_add]
      exact C.add_mem ha hb
    · intro k a _ ha
      rw [map_smul]
      exact C.smul_mem k ha
  have onto : C.map q.toLinearMap = ⊤ := by
    rw [show C = Submodule.span K S from rfl, Submodule.map_span]
    exact spansQuotient
  have grades (n : ℕ) : G n ≤ W.restrictScalars K := by
    induction n using Nat.strongRecOn with
    | ind n earlier =>
      intro a ha
      have represented : q a ∈ C.map q.toLinearMap := by rw [onto]; exact Submodule.mem_top
      obtain ⟨b, hb, same⟩ := represented
      have difference : a-b ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (by
        change q (a-b) = 0
        rw [map_sub, show q b = q a from same, sub_self])
      have projectedIdeal {z : A} (hz : z ∈ I) :
          ∀ c : A, GradedAlgebra.proj G n (z*c) ∈ W := by
        refine Submodule.span_induction (p := fun z _ => ∀ c : A, GradedAlgebra.proj G n (z*c) ∈ W)
          ?_ ?_ ?_ ?_ hz
        · intro z member c
          have degree := linear z member
          by_cases zero : n = 0
          · subst n
            rw [GradedAlgebra.proj_apply,
              DirectSum.coe_decompose_mul_of_left_mem_of_not_le G degree (by decide)]
            exact W.zero_mem
          · rw [GradedAlgebra.proj_apply,
              DirectSum.coe_decompose_mul_of_left_mem_of_le G degree (by omega : 1 ≤ n)]
            obtain ⟨i, value⟩ := List.mem_iff_get.mp member
            have variableValue : algebraMap P A (MvPolynomial.X i) = z := by
              change phi (MvPolynomial.X i) = z
              exact (MvPolynomial.aeval_X _ _).trans value
            rw [← variableValue, ← Algebra.smul_def]
            exact W.smul_mem _ (earlier (n-1) (by omega) (DirectSum.decompose G c (n-1)).property)
        · intro c
          rw [zero_mul, map_zero]
          exact W.zero_mem
        · intro u v _ _ hu hv c
          rw [add_mul, map_add]
          exact W.add_mem (hu c) (hv c)
        · intro k z _ inside c
          change GradedAlgebra.proj G n ((k*z)*c) ∈ W
          rw [mul_comm k z, mul_assoc]
          exact inside _
      have diff : GradedAlgebra.proj G n (a-b) ∈ W := by
        simpa only [mul_one] using projectedIdeal difference 1
      have a_project : GradedAlgebra.proj G n a = a := by
        rw [GradedAlgebra.proj_apply, DirectSum.decompose_of_mem_same G ha]
      rw [map_sub, a_project] at diff
      have sum := W.add_mem diff (included (project_mem n hb))
      exact sub_add_cancel a _ ▸ sum
  have spans : W = ⊤ := by
    apply top_unique
    intro x _
    rw [← DirectSum.sum_support_decompose G x]
    exact Submodule.sum_mem W fun j _ => grades j (DirectSum.decompose G x j).property
  exact spans

/-- The actual polynomial parameter map is finite, with no Cohen–Macaulay
or freeness hypothesis. Finite quotient generators can be lifted
arbitrarily: take all homogeneous components of those lifts. -/
theorem finite_parameter_map_of_finite_reduction (xs : List A)
    (linear : ∀ x ∈ xs, x ∈ G 1)
    (finite : Module.Finite K (A ⧸ Ideal.ofList xs)) :
    (MvPolynomial.aeval (R := K) xs.get).Finite := by
  classical
  let P := MvPolynomial (Fin xs.length) K
  let phi : P →ₐ[K] A := MvPolynomial.aeval xs.get
  let _ : Algebra P A := phi.toRingHom.toAlgebra
  let I := Ideal.ofList xs
  let q := Ideal.Quotient.mkₐ K I
  obtain ⟨seeds, spanSeeds⟩ := finite.fg_top
  obtain ⟨lift, lift_spec⟩ := (Ideal.Quotient.mk_surjective (I := I)).hasRightInverse
  let parts (b : A ⧸ I) : Finset A := (DirectSum.decompose G (lift b)).support.image
    fun j => (DirectSum.decompose G (lift b) j : A)
  let generators : Finset A := seeds.biUnion parts
  let C : Submodule K A := Submodule.span K (generators : Set A)
  have lift_mem {b : A ⧸ I} (hb : b ∈ seeds) : lift b ∈ C := by
    rw [← DirectSum.sum_support_decompose G (lift b)]
    refine Submodule.sum_mem C fun j hj => ?_
    apply Submodule.subset_span
    exact Finset.mem_biUnion.mpr ⟨b, hb, Finset.mem_image.mpr ⟨j, hj, rfl⟩⟩
  have homogeneous (a : A) (ha : a ∈ generators) : ∃ j, a ∈ G j := by
    obtain ⟨b, _, apart⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨j, _, eq⟩ := Finset.mem_image.mp apart
    exact ⟨j, eq ▸ (DirectSum.decompose G (lift b) j).property⟩
  have onto : C.map q.toLinearMap = ⊤ := by
    apply top_unique
    rw [← spanSeeds]
    apply Submodule.span_le.mpr
    intro b hb
    exact ⟨lift b, lift_mem hb, lift_spec b⟩
  have imageSpans : Submodule.span K (Ideal.Quotient.mk I '' (generators : Set A)) = ⊤ := by
    rw [← show C.map q.toLinearMap =
      Submodule.span K (Ideal.Quotient.mk I '' (generators : Set A)) from Submodule.map_span _ _]
    exact onto
  have spans := spans_over_parameter_algebra_of_homogeneous_lifts G xs linear
    (generators : Set A) homogeneous imageSpans
  change Module.Finite P A
  exact ⟨⟨generators, spans⟩⟩

end

end KiwiLean.R402.FiniteOverLinearParameters
