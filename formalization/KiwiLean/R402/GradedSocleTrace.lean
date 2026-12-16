module

public import KiwiLean.R402.ActualGradedQuotient
public import KiwiLean.R402.ConnectedGradedArtinian
public import KiwiLean.R402.IntrinsicArtinianGorenstein
public import KiwiLean.R402.FrobeniusReduction

@[expose] public section

/-!
# The intrinsic one-dimensional socle gives a homogeneous trace

The last nonzero grade is killed by the positive ideal, so it is
the whole socle when that socle is one-dimensional. Project to
this grade and read a nonzero socle coordinate. Every nonzero
element has a nonzero multiple in the actual socle, so this
homogeneous trace gives a perfect multiplication pairing.
-/

set_option autoImplicit false

namespace KiwiLean.R402.GradedSocleTrace

open Module ArtinianSocle ArtinianSocleTrace
open ConnectedGradedArtinian ActualGradedQuotient RegularLinearGradedReduction
open scoped BigOperators

noncomputable section

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]
variable (G : ℕ → Submodule K A) [GradedAlgebra G]

section Local

variable [FiniteDimensional K A] [IsLocalRing A]

/-- Only positive pieces occur in a maximal ideal element.
Thus every above-zero factor kills elements of the last degree. -/
theorem top_le_socle (connected : finrank K (G 0) = 1) {d : ℕ}
    (above : ∀ n, d < n → G n = ⊥) :
    G d ≤ ((socle A : Submodule A A).restrictScalars K) := by
  classical
  intro x hx
  apply mem_socle_iff.mpr
  intro r hr
  have zero := (mem_maximalIdeal_iff_component_zero_eq_zero G connected r).mp hr
  calc
    r * x = (∑ n ∈ (DirectSum.decompose G r).support,
          (DirectSum.decompose G r n : A)) * x := by
        rw [DirectSum.sum_support_decompose]
    _ = 0 := by
      rw [Finset.sum_mul]
      apply Finset.sum_eq_zero
      intro n _
      by_cases atZero : n = 0
      · rw [atZero, zero, zero_mul]
      · have h := SetLike.GradedMul.mul_mem (DirectSum.decompose G r n).property hx
        have larger : d < n + d := by omega
        rw [above _ larger] at h
        exact (Submodule.mem_bot K).mp h

/-- A one-dimensional actual socle forces the trace supported in its
unique top grade to be a perfect multiplication functional. -/
theorem exists_homogeneous_perfect_trace (connected : finrank K (G 0) = 1)
    (socleOne : finrank K ((socle A : Submodule A A).restrictScalars K) = 1) :
    ∃ (d : ℕ) (τ : A →ₗ[K] K),
      finrank K (G d) = 1 ∧ (∀ n, d < n → G n = ⊥) ∧
      (∀ n, n ≠ d → ∀ x ∈ G n, τ x = 0) ∧
      Function.Surjective (FrobeniusReduction.relativePairing τ) := by
  classical
  obtain ⟨d, topNonzero, above⟩ := exists_last_degree G
  have hex : ∃ s ∈ G d, (s : A) ≠ 0 := by
    by_contra! absent
    exact topNonzero (le_antisymm
      (fun s hs ↦ (Submodule.mem_bot K).mpr (absent s hs)) bot_le)
  obtain ⟨s, hs, snz⟩ := hex
  let S := (socle A : Submodule A A).restrictScalars K
  have topSocle : G d = S := by
    apply Submodule.eq_of_le_of_finrank_le (top_le_socle G connected above)
    change finrank K ((socle A : Submodule A A).restrictScalars K) ≤ finrank K (G d)
    rw [socleOne]
    exact Nat.succ_le_of_lt (Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨⟨s, hs⟩, fun e ↦ snz (congrArg Subtype.val e)⟩)
  obtain ⟨f, fOne⟩ := Module.Projective.exists_dual_eq_one K snz
  let τ := f.comp (GradedAlgebra.proj G d)
  have tau_on_top (x : A) (hx : x ∈ G d) : τ x = f x := by
    simp only [τ, LinearMap.comp_apply, GradedAlgebra.proj_apply,
      DirectSum.decompose_of_mem_same G hx]
  have sSocle : s ∈ S := topSocle ▸ hs
  have snz' : (⟨s, sSocle⟩ : S) ≠ 0 := fun e ↦ snz (congrArg Subtype.val e)
  have detects_socle (x : A) (hx : x ∈ socle A) (nz : x ≠ 0) : τ x ≠ 0 := by
    obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one socleOne snz' (⟨x, hx⟩ : S)
    have cs : c • s = x := congrArg (fun z : S ↦ (z : A)) hc
    have cnz : c ≠ 0 := by
      intro e
      rw [e, zero_smul] at cs
      exact nz cs.symm
    have xt : x ∈ G d := topSocle.symm ▸ (show x ∈ S from hx)
    rw [tau_on_top x xt, ← cs, map_smul, fOne, smul_eq_mul, mul_one]
    exact cnz
  have separates (x : A) (hx : x ≠ 0) : ∃ y : A, τ (x * y) ≠ 0 := by
    obtain ⟨y, ynz, hy⟩ := exists_nonzero_socle_multiple_of_nilpotent
      (maximalIdeal_nilpotent_of_finite K (A := A)) hx
    exact ⟨y, mul_comm y x ▸ detects_socle (y * x) hy ynz⟩
  have support (n : ℕ) (nd : n ≠ d) (x : A) (hx : x ∈ G n) : τ x = 0 := by
    simp only [τ, LinearMap.comp_apply, GradedAlgebra.proj_apply,
      DirectSum.decompose_of_mem_ne G hx nd, map_zero]
  let : (multiplicationPairing τ).IsPerfPair := isPerfPair_of_separates τ separates
  exact ⟨d, τ, (topSocle ▸ socleOne : finrank K (G d) = 1), above, support,
    (LinearMap.IsPerfPair.bijective_left (multiplicationPairing τ)).surjective⟩

end Local

/-- The degree-zero quotient component is still the ground field:
the image of the old one-dimensional component contains the nonzero unit. -/
theorem residue_connected (I : Ideal A) [Nontrivial (A ⧸ I)]
    (connected : finrank K (G 0) = 1) :
    finrank K (quotientDegree G I 0) = 1 := by
  let : FiniteDimensional K (G 0) := Module.finite_of_finrank_pos (by omega)
  have upper : finrank K (quotientDegree G I 0) ≤ 1 :=
    connected ▸ Submodule.finrank_map_le (Ideal.Quotient.mkₐ K I).toLinearMap (G 0)
  have u : (1 : A ⧸ I) ∈ quotientDegree G I 0 :=
    ⟨1, SetLike.GradedOne.one_mem, map_one (Ideal.Quotient.mk I)⟩
  let _ : Module.Finite K (quotientDegree G I 0) :=
    Module.Finite.of_surjective _ (gradeQuotient_surjective G I 0)
  have positive : 0 < finrank K (quotientDegree G I 0) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨⟨1,u⟩, fun e ↦ one_ne_zero (congrArg Subtype.val e)⟩
  omega

/-- Intrinsic injective dimension zero of the actual homogeneous quotient
supplies the graded trace. Neither the top degree nor its pairing
is assumed, and the grading and residue map are constructed here. -/
theorem residue_perfect_of_injectiveDimensionLE_zero (I : Ideal A)
    [FiniteDimensional K (A ⧸ I)] [Nontrivial (A ⧸ I)]
    [CategoryTheory.HasInjectiveDimensionLE (ModuleCat.of (A ⧸ I) (A ⧸ I)) 0]
    (connected : finrank K (G 0) = 1) (homogeneous : I.IsHomogeneous G) :
    ∃ (d : ℕ) (τ : (A ⧸ I) →ₗ[K] K),
      finrank K (quotientDegree G I d) = 1 ∧
      (∀ n, d < n → quotientDegree G I n = ⊥) ∧
      (∀ n, n ≠ d → ∀ x ∈ quotientDegree G I n, τ x = 0) ∧
      Function.Surjective (FrobeniusReduction.relativePairing τ) := by
  let F := quotientDegree G I
  let : GradedAlgebra F := residueGradedAlgebra G I homogeneous
  have finiteConnected : finrank K (F 0) = 1 := residue_connected G I connected
  let : IsLocalRing (A ⧸ I) := isLocalRing_of_connected F finiteConnected
  let ε := gradedAugmentation F finiteConnected
  obtain ⟨dimension, _⟩ :=
    IntrinsicArtinianGorenstein.specialFiber_of_injectiveDimensionLE_zero ε
  exact exists_homogeneous_perfect_trace F finiteConnected dimension

end

end KiwiLean.R402.GradedSocleTrace
