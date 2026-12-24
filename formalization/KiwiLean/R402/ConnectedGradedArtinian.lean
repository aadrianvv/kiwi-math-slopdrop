module

public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.Nilpotent.Lemmas
public import Mathlib.Order.Preorder.Finite

@[expose] public section

/-!
# A finite connected nonnegative grading is local

There are only finitely many nonzero homogeneous components.
Positive-degree elements are nilpotent and every element is a
degree-zero scalar plus a nilpotent. Thus the canonical projection
to the ground field is the actual local residue map.
-/

set_option autoImplicit false

namespace KiwiLean.R402.ConnectedGradedArtinian

open Module DirectSum

noncomputable section

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]
variable (G : ℕ → Submodule K A) [GradedAlgebra G]

theorem finite_nonzero_degrees [FiniteDimensional K A] :
    {n : ℕ | G n ≠ ⊥}.Finite :=
  WellFoundedGT.finite_ne_bot_of_iSupIndep
    (DirectSum.Decomposition.isInternal G).submodule_iSupIndep

/-- The largest nonzero graded piece exists for a finite-dimensional,
nonzero graded algebra, including the case when that piece is degree zero. -/
theorem exists_last_degree [FiniteDimensional K A] [Nontrivial A] :
    ∃ d, G d ≠ ⊥ ∧ ∀ n, d < n → G n = ⊥ := by
  classical
  have zeroGrade : G 0 ≠ ⊥ := by
    intro h
    have one : (1 : A) ∈ G 0 := SetLike.GradedOne.one_mem
    rw [h] at one
    exact one_ne_zero ((Submodule.mem_bot K).mp one)
  obtain ⟨d, largest⟩ := (finite_nonzero_degrees G).exists_maximal ⟨0, zeroGrade⟩
  refine ⟨d, largest.prop, fun n greater ↦ ?_⟩
  by_contra h
  exact (not_le_of_gt greater) (largest.2 h greater.le)

theorem positive_degree_nilpotent [FiniteDimensional K A] [Nontrivial A]
    {n : ℕ} (positive : 0 < n) {x : A} (hx : x ∈ G n) : IsNilpotent x := by
  obtain ⟨d, _, above⟩ := exists_last_degree G
  refine ⟨d + 1, ?_⟩
  have index : d < (d + 1) * n := by
    have lower := Nat.mul_le_mul_left (d + 1) (Nat.succ_le_of_lt positive)
    simp only [Nat.mul_one] at lower
    omega
  have p : x ^ (d + 1) ∈ G ((d + 1) * n) := by
    simpa only [Nat.nsmul_eq_mul] using SetLike.pow_mem_graded (A := G) (d + 1) hx
  rw [above _ index] at p
  exact (Submodule.mem_bot K).mp p

/-- All the positive components together are in the nilradical. -/
theorem nilpotent_positive_part [FiniteDimensional K A] [Nontrivial A] (x : A) :
    IsNilpotent (x - GradedRing.projZeroRingHom G x) := by
  apply mem_nilradical.mp
  refine DirectSum.Decomposition.inductionOn G (motive :=
    fun y ↦ y - GradedRing.projZeroRingHom G y ∈ nilradical A) ?_ ?_ ?_ x
  · simp
  · intro n y
    change (y : A) - (DirectSum.decompose G (y : A) 0 : A) ∈ nilradical A
    by_cases zn : n = 0
    · subst n
      rw [DirectSum.decompose_of_mem_same G y.property, sub_self]
      exact (nilradical A).zero_mem
    · rw [DirectSum.decompose_of_mem_ne G y.property zn, sub_zero]
      exact mem_nilradical.mpr (positive_degree_nilpotent G (Nat.pos_of_ne_zero zn) y.property)
  · intro a b ha hb
    rw [map_add, add_sub_add_comm]
    exact (nilradical A).add_mem ha hb

theorem scalar_of_degree_zero [Nontrivial A] (connected : finrank K (G 0) = 1)
    {x : A} (hx : x ∈ G 0) : ∃ c : K, algebraMap K A c = x := by
  have hspan : G 0 = Submodule.span K ({1} : Set A) :=
    eq_span_singleton_of_mem_of_finrank_eq_one connected
      (SetLike.GradedOne.one_mem (A := G)) one_ne_zero
  rw [hspan] at hx
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hx
  exact ⟨c, by simpa only [Algebra.smul_def, mul_one] using hc⟩

/-- The canonical identification of the connected degree-zero
subalgebra with the scalar field. -/
def degreeZeroEquiv [Nontrivial A] (connected : finrank K (G 0) = 1) :
    K ≃ₐ[K] G 0 := by
  apply AlgEquiv.ofBijective (Algebra.ofId K (G 0))
  constructor
  · intro r s h
    exact (FaithfulSMul.algebraMap_injective K A)
      (congrArg (fun v : G 0 ↦ (v : A)) h)
  · intro x
    obtain ⟨c, hc⟩ := scalar_of_degree_zero G connected x.property
    exact ⟨c, Subtype.ext hc⟩

/-- The residue augmentation is projection to degree zero, read as a scalar. -/
def gradedAugmentation [Nontrivial A] (connected : finrank K (G 0) = 1) : A →ₐ[K] K :=
  let projection : A →ₐ[K] G 0 :=
    { GradedRing.projZeroRingHom' G with
      commutes' := fun r ↦
        GradedRing.projZeroRingHom'_apply_coe G (algebraMap K (G 0) r) }
  (degreeZeroEquiv G connected).symm.toAlgHom.comp projection

theorem isUnit_iff_component_zero_ne [FiniteDimensional K A] [Nontrivial A]
    (connected : finrank K (G 0) = 1) (x : A) :
    IsUnit x ↔ (DirectSum.decompose G x 0 : A) ≠ 0 := by
  let p := GradedRing.projZeroRingHom G
  change IsUnit x ↔ p x ≠ 0
  constructor
  · intro hx
    exact (hx.map p).ne_zero
  · intro hn
    obtain ⟨c, hc⟩ := scalar_of_degree_zero G connected (DirectSum.decompose G x 0).property
    change algebraMap K A c = p x at hc
    have unit : IsUnit (p x) := by
      rw [← hc]
      apply IsUnit.map (algebraMap K A)
      rw [isUnit_iff_ne_zero]
      intro z
      exact hn (by rw [← hc, z, map_zero])
    have h : IsUnit (p x + (x - p x)) :=
      (nilpotent_positive_part G x).isUnit_add_left_of_commute unit
        (Commute.all (x - p x) (p x))
    simpa only [add_comm (p x) (x - p x), sub_add_cancel] using h

/-- A finite-dimensional nontrivial connected graded algebra is local. -/
theorem isLocalRing_of_connected [FiniteDimensional K A] [Nontrivial A]
    (connected : finrank K (G 0) = 1) : IsLocalRing A := by
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  intro x
  by_cases zero : (DirectSum.decompose G x 0 : A) = 0
  · right
    have h := nilpotent_positive_part G x
    change IsNilpotent (x - (DirectSum.decompose G x 0 : A)) at h
    rw [zero, sub_zero] at h
    exact h.isUnit_one_sub
  · exact Or.inl ((isUnit_iff_component_zero_ne G connected x).mpr zero)

theorem mem_maximalIdeal_iff_component_zero_eq_zero
    [FiniteDimensional K A] [IsLocalRing A] (connected : finrank K (G 0) = 1)
    (x : A) : x ∈ IsLocalRing.maximalIdeal A ↔ (DirectSum.decompose G x 0 : A) = 0 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_component_zero_ne G connected,
    not_not]

end

end KiwiLean.R402.ConnectedGradedArtinian
