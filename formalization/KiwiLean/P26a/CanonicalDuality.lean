module

public import KiwiLean.P26a.CanonicalTrace

public section

/-!
# Duality from the absence of lower socle elements

Multiplying successively by degree-one elements reaches the socle from
every nonzero homogeneous vector. A trace separating the top component
then gives injective maps into the complementary duals, in both
directions.
-/

set_option autoImplicit false

namespace KiwiLean.P26a.FaceRing.Canonical

open Module

variable {F A : Type*} [Field F] [CommRing A] [Algebra F A] {U : Submodule F A}

/-- No homogeneous element in degrees below five is killed by all
degree-one elements, except zero. -/
@[expose] def NoLowerSocle (U : Submodule F A) : Prop :=
  ∀ k < 5, ∀ x ∈ U ^ k, (∀ y ∈ U, x * y = 0) → x = 0

variable {tr : A →ₗ[F] F} (lower : NoLowerSocle U)
    (top : ∀ a ∈ U ^ 5, tr a = 0 → a = 0) {i j : ℕ}

include lower top in
theorem separate (eq : i+j=5) (x : A) (hx : x ∈ U ^ i)
    (hz : ∀ y ∈ U ^ j, tr (x * y) = 0) : x = 0 := by
  induction j generalizing i x with
  | zero =>
    have h := hz 1 (by rw [pow_zero]; exact Submodule.one_le.mp le_rfl)
    rw [mul_one] at h
    apply top x _ h
    rwa [show i = 5 by omega] at hx
  | succ k ih =>
    apply lower i (by omega) x hx
    intro y hy
    refine ih (i := i+1) (by omega) (x*y) ?_ ?_
    · rw [pow_succ]
      exact Submodule.mul_mem_mul hx hy
    · intro z hz'
      rw [mul_assoc]
      apply hz
      rw [pow_succ']
      exact Submodule.mul_mem_mul hy hz'

variable [FiniteDimensional F A]

set_option backward.isDefEq.respectTransparency.types false in
include lower top in
theorem dimension_le (eq : i+j=5) :
    finrank F (U ^ i : Submodule F A) ≤ finrank F (U ^ j : Submodule F A) := by
  let M := U ^ i
  let N := U ^ j
  let f : M →ₗ[F] Dual F N := LinearMap.mk₂ F (fun (x : M) (y : N) => tr ((x : A) * y))
      (fun a b c => by simp [add_mul]) (fun a b c => by simp)
      (fun a b c => by simp [mul_add]) (fun a b c => by simp)
  have inj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    apply Subtype.ext
    apply separate lower top eq x x.property
    intro y hy
    exact congrArg (fun g : Dual F N => g ⟨y,hy⟩) (LinearMap.mem_ker.mp hx)
  have le := LinearMap.finrank_le_finrank_of_injective inj
  rw [Subspace.dual_finrank_eq] at le
  exact le

include lower top in
theorem dimension_eq (eq : i+j=5) :
    finrank F (U ^ i : Submodule F A) = finrank F (U ^ j : Submodule F A) :=
  le_antisymm (dimension_le lower top eq) (dimension_le lower top (by omega))

#print axioms separate
#print axioms dimension_eq

end KiwiLean.P26a.FaceRing.Canonical
