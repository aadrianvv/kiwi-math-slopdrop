module

public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.RingTheory.Regular.RegularSequence

/-!
# Localizing a connected grading at nonzero constant terms

If a denominator has nonzero degree-zero part and a class in a
homogeneous quotient is nonzero, the least nonzero graded component
of the class survives multiplication by that denominator. This
faithfulness is what makes regularity checked at the homogeneous
irrelevant maximal ideal descend to the unlocalized ring.
-/

@[expose] public section

open RingTheory.Sequence
open scoped Pointwise

namespace KiwiLean.R402.HomogeneousLocalizationFaithful

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]
variable (G : ℕ → Submodule K A) [GradedAlgebra G]

/-- A nonzero scalar constant term cannot annihilate a nonzero
class in a quotient by a homogeneous ideal. -/
theorem mem_homogeneousIdeal_of_mul_of_constant_nonzero
    (connected : G 0 = 1) {I : Ideal A} (homogeneous : I.IsHomogeneous G)
    {s a : A} (constant : GradedRing.proj G 0 s ≠ 0)
    (product : s*a ∈ I) : a ∈ I := by
  classical
  by_contra missing
  have someBad : ∃ n : ℕ, GradedRing.proj G n a ∉ I := by
    by_contra! all
    apply missing
    rw [← DirectSum.sum_support_decompose G a]
    exact I.sum_mem fun i _ => all i
  let n := Nat.find someBad
  have nBad : GradedRing.proj G n a ∉ I := Nat.find_spec someBad
  have earlier (i : ℕ) (lt : i < n) : GradedRing.proj G i a ∈ I := by
    by_contra notIn
    exact (Nat.find_min someBad lt) notIn
  let D := (DirectSum.decompose G s).support
  have zeroD : 0 ∈ D := DFinsupp.mem_support_iff.mpr fun z => constant (congrArg Subtype.val z)
  let part (j : ℕ) := GradedRing.proj G n ((DirectSum.decompose G s j : A)*a)
  have expansion : GradedRing.proj G n (s*a) = ∑ j ∈ D, part j := by
    conv_lhs => rw [← DirectSum.sum_support_decompose G s, Finset.sum_mul, map_sum]
  have rest : (∑ j ∈ D.erase 0, part j) ∈ I := by
    apply I.sum_mem
    intro j hj
    have positive : 0 < j := Nat.pos_of_ne_zero (Finset.mem_erase.mp hj).1
    have inGrade := (DirectSum.decompose G s j).property
    by_cases small : j ≤ n
    · change GradedRing.proj G n ((DirectSum.decompose G s j : A)*a) ∈ I
      rw [GradedRing.proj_apply, DirectSum.coe_decompose_mul_of_left_mem_of_le G inGrade small]
      exact I.mul_mem_left _ (earlier (n-j) (by omega))
    · change GradedRing.proj G n ((DirectSum.decompose G s j : A)*a) ∈ I
      rw [GradedRing.proj_apply, DirectSum.coe_decompose_mul_of_left_mem_of_not_le G inGrade small]
      exact I.zero_mem
  have middle : GradedRing.proj G n (s*a) ∈ I := homogeneous n product
  rw [expansion, ← Finset.add_sum_erase D part zeroD] at middle
  have head : part 0 ∈ I := by
    simpa only [add_sub_cancel_right] using I.sub_mem middle rest
  have headEq : part 0 = GradedRing.proj G 0 s * GradedRing.proj G n a := by
    rw [show part 0 = GradedRing.proj G n ((DirectSum.decompose G s 0 : A)*a) from rfl,
      GradedRing.proj_apply,
      DirectSum.coe_decompose_mul_of_left_mem_zero G (DirectSum.decompose G s 0).property]
    rfl
  rw [headEq] at head
  have gradeZero : GradedRing.proj G 0 s ∈ (1 : Submodule K A) :=
    connected.le (DirectSum.decompose G s 0).property
  obtain ⟨k,kEq⟩ := Submodule.mem_one.mp gradeZero
  have kValue : algebraMap K A k = GradedRing.proj G 0 s := kEq
  have kNonzero : k ≠ 0 := by
    intro kz
    rw [kz, map_zero] at kValue
    exact constant kValue.symm
  rw [← kValue] at head
  exact nBad ((I.unit_mul_mem_iff_mem ((isUnit_iff_ne_zero.mpr kNonzero).map (algebraMap K A))).mp head)

/-- Extending a homogeneous ideal along a localization that avoids
the irrelevant ideal and contracting back leaves that ideal unchanged. -/
theorem comap_localized_homogeneousIdeal_eq (connected : G 0 = 1)
    {I : Ideal A} (homogeneous : I.IsHomogeneous G) (D : Submonoid A)
    (outside : ∀ d ∈ D, d ∉ (HomogeneousIdeal.irrelevant G).toIdeal)
    (B : Type*) [CommRing B] [Algebra A B] [IsLocalization D B] :
    (I.map (algebraMap A B)).comap (algebraMap A B) = I := by
  apply le_antisymm _ Ideal.le_comap_map
  intro a ha
  obtain ⟨s, sD, sa⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff D B I a).mp ha
  have nonzero : GradedRing.proj G 0 s ≠ 0 :=
    fun eq => outside s sD ((HomogeneousIdeal.mem_irrelevant_iff G s).mpr eq)
  exact mem_homogeneousIdeal_of_mul_of_constant_nonzero G connected homogeneous nonzero sa

/-- The actual quotient embeds in its localized quotient. -/
theorem quotientMap_injective_of_homogeneous (connected : G 0 = 1)
    {I : Ideal A} (homogeneous : I.IsHomogeneous G) (D : Submonoid A)
    (outside : ∀ d ∈ D, d ∉ (HomogeneousIdeal.irrelevant G).toIdeal)
    (B : Type*) [CommRing B] [Algebra A B] [IsLocalization D B] :
    Function.Injective (Ideal.quotientMap (I.map (algebraMap A B)) (algebraMap A B)
      (I := I) Ideal.le_comap_map) :=
  Ideal.quotientMap_injective'
    (comap_localized_homogeneousIdeal_eq G connected homogeneous D outside B).le

/-- Weak regularity of a homogeneous sequence can be checked in a
localization whose denominators have nonzero constant term. Each
prefix quotient embeds, and its multiplication map is the restriction
of the corresponding localized multiplication map. -/
theorem weaklyRegular_of_localized_homogeneous (connected : G 0 = 1)
    (D : Submonoid A) (outside : ∀ d ∈ D, d ∉ (HomogeneousIdeal.irrelevant G).toIdeal)
    (B : Type*) [CommRing B] [Algebra A B] [IsLocalization D B]
    (xs : List A) (homogeneous : ∀ x ∈ xs, SetLike.IsHomogeneousElem G x)
    (regular : IsWeaklyRegular B (xs.map (algebraMap A B))) : IsWeaklyRegular A xs := by
  apply (isWeaklyRegular_iff_Fin A xs).mpr
  intro i
  let j : Fin (xs.map (algebraMap A B)).length := ⟨i.val, by rw [List.length_map]; exact i.isLt⟩
  let I := Ideal.ofList (xs.take i.val)
  let J := I.map (algebraMap A B)
  have hI : I.IsHomogeneous G :=
    Ideal.homogeneous_span G _ fun x hx => homogeneous x (List.mem_of_mem_take hx)
  have aIdeal : Ideal.ofList (xs.take i.val) • (⊤ : Submodule A A) = (I : Submodule A A) := by
    change I • (⊤ : Ideal A) = I
    simp
  have bIdeal :
      Ideal.ofList ((xs.map (algebraMap A B)).take j.val) • (⊤ : Submodule B B) =
        (J : Submodule B B) := by
    change Ideal.ofList ((xs.map (algebraMap A B)).take i.val) • (⊤ : Ideal B) = J
    rw [← List.map_take, ← Ideal.map_ofList]
    simp [J, I]
  have regB := (isWeaklyRegular_iff_Fin B _).mp regular j
  rw [aIdeal]
  rw [bIdeal] at regB
  let q : A ⧸ I →+* B ⧸ J := Ideal.quotientMap J (algebraMap A B) Ideal.le_comap_map
  have inj : Function.Injective q := quotientMap_injective_of_homogeneous G connected hI D outside B
  have letter : (xs.map (algebraMap A B))[j] = algebraMap A B xs[i] := by simp [j]
  have tracks (a : A ⧸ I) : q (xs[i] • a) = (xs.map (algebraMap A B))[j] • q a := by
    change q (Ideal.Quotient.mk I xs[i] * a) =
      Ideal.Quotient.mk J (xs.map (algebraMap A B))[j] * q a
    rw [map_mul, show q (Ideal.Quotient.mk I xs[i]) = Ideal.Quotient.mk J (algebraMap A B xs[i])
      from Ideal.quotientMap_mk, letter]
  intro a b eq
  apply inj
  apply regB
  change (xs.map (algebraMap A B))[j] • q a = (xs.map (algebraMap A B))[j] • q b
  rw [← tracks, ← tracks]
  exact congrArg q eq

end KiwiLean.R402.HomogeneousLocalizationFaithful
