module

public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.RingTheory.Ideal.Quotient.Operations

@[expose] public section

/-!
# Relative Frobenius duality and the residue quotient

For a finite free parameter algebra, a perfect multiplication
functional remains nondegenerate after specializing the parameters to
zero. The proof uses coordinate functionals of an actual source
basis. It does not posit nondegeneracy on the quotient.
-/

set_option autoImplicit false

namespace KiwiLean.R402.FrobeniusReduction

open Module
open scoped BigOperators

noncomputable section

variable {K R A ι : Type*} [Field K] [CommRing R] [CommRing A]
variable [Algebra K R] [Algebra R A] [Algebra K A] [IsScalarTower K R A]

/-- The specialization ideal extended to the actual source algebra. -/
abbrev augmentationIdeal (A : Type*) [CommRing A] [Algebra R A]
    (residue : R →ₐ[K] K) : Ideal A :=
  (RingHom.ker residue.toRingHom).map (algebraMap R A)

/-- The source multiplication pairing over the parameter algebra. -/
def relativePairing (T : A →ₗ[R] R) : A →ₗ[R] Module.Dual R A :=
  (LinearMap.mul R A).compr₂ T

@[simp] theorem relativePairing_apply (T : A →ₗ[R] R) (x y : A) :
    relativePairing T x y = T (x * y) := rfl

omit [Algebra K A] [IsScalarTower K R A] in
theorem specializes_zero_on_ideal (residue : R →ₐ[K] K) (T : A →ₗ[R] R)
    {x : A} (hx : x ∈ augmentationIdeal A residue) (y : A) :
    residue (T (x * y)) = 0 := by
  change x ∈ Ideal.span ((algebraMap R A) '' (RingHom.ker residue.toRingHom : Set R)) at hx
  revert y
  refine Submodule.span_induction (p := fun x _ => ∀ y : A, residue (T (x * y)) = 0) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨r, hr, rfl⟩ y
    have killed : residue r = 0 := hr
    rw [← Algebra.smul_def, map_smul, smul_eq_mul, map_mul, killed, zero_mul]
  · intro y
    simp
  · intro a b _ _ ha hb y
    rw [add_mul, map_add, map_add, ha, hb, add_zero]
  · intro c a _ ha y
    change residue (T ((c * a) * y)) = 0
    rw [mul_comm c a, mul_assoc]
    exact ha _

def traceBeforeQuotient (residue : R →ₐ[K] K) (T : A →ₗ[R] R) : A →ₗ[K] K :=
  residue.toLinearMap.comp (T.restrictScalars K)

/-- The functional on the literal ideal quotient, by specialization of the
source trace. -/
def residueTrace (residue : R →ₐ[K] K) (T : A →ₗ[R] R) :
    (A ⧸ augmentationIdeal A residue) →ₗ[K] K := by
  let f := (Ideal.Quotient.mkₐ K (augmentationIdeal A residue)).toLinearMap
  refine (f.liftOfSurjective (show Function.Surjective f from Ideal.Quotient.mk_surjective))
    ⟨traceBeforeQuotient residue T, ?_⟩
  intro x h
  have xzero : Ideal.Quotient.mk (augmentationIdeal A residue) x = 0 := LinearMap.mem_ker.mp h
  have killed := specializes_zero_on_ideal residue T (Ideal.Quotient.eq_zero_iff_mem.mp xzero) (1 : A)
  apply LinearMap.mem_ker.mpr
  change residue (T x) = 0
  simpa only [mul_one] using killed

@[simp] theorem residueTrace_mk (residue : R →ₐ[K] K) (T : A →ₗ[R] R) (x : A) :
    residueTrace residue T (Ideal.Quotient.mk (augmentationIdeal A residue) x) = residue (T x) := by
  unfold residueTrace
  let f := (Ideal.Quotient.mkₐ K (augmentationIdeal A residue)).toLinearMap
  change (f.liftOfSurjective (show Function.Surjective f from Ideal.Quotient.mk_surjective))
      ⟨traceBeforeQuotient residue T, _⟩ (f x) = residue (T x)
  rw [LinearMap.equivOfSurjective_apply]
  rfl

omit [Algebra K A] [IsScalarTower K R A] in
/-- If all reduced coordinates are zero, the element is in the
parameter ideal. The basis expansion is an equality in A. -/
private theorem mem_augmentationIdeal_of_coords [Fintype ι] (residue : R →ₐ[K] K)
    (b : Basis ι R A) {x : A} (coords : ∀ i, residue (b.coord i x) = 0) :
    x ∈ augmentationIdeal A residue := by
  rw [← b.sum_repr x]
  refine Submodule.sum_mem _ fun i _ => ?_
  have hi : b.repr x i ∈ RingHom.ker residue.toRingHom := by
    change residue (b.repr x i) = 0
    exact coords i
  have mem := Ideal.mem_map_of_mem (algebraMap R A) hi
  rw [Algebra.smul_def]
  exact Ideal.mul_mem_right _ _ mem

/-- The specialized pairing has zero radical, assuming relative duality
over the parameter algebra. A basis coordinate which survives in K
is represented by multiplication with a dual element of A. -/
theorem residueTrace_separates [Fintype ι] (residue : R →ₐ[K] K) (b : Basis ι R A)
    (T : A →ₗ[R] R) (duality : Function.Surjective (relativePairing T))
    {q : A ⧸ augmentationIdeal A residue} (nonzero : q ≠ 0) :
    ∃ w : A ⧸ augmentationIdeal A residue, residueTrace residue T (q * w) ≠ 0 := by
  classical
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
  have present : ∃ i, residue (b.coord i x) ≠ 0 := by
    by_contra! absent
    exact nonzero (Ideal.Quotient.eq_zero_iff_mem.mpr (mem_augmentationIdeal_of_coords residue b absent))
  obtain ⟨i, hi⟩ := present
  obtain ⟨v, hv⟩ := duality (b.coord i)
  refine ⟨Ideal.Quotient.mk (augmentationIdeal A residue) v, ?_⟩
  rw [← map_mul, residueTrace_mk, mul_comm x v, ← relativePairing_apply, hv]
  exact hi

omit [Algebra K A] [IsScalarTower K R A] in
/-- A nonempty relative basis and the dual coordinate of one of its
vectors certify that the quotient itself is not the zero ring. -/
theorem residueQuotient_nontrivial [Nonempty ι] (residue : R →ₐ[K] K) (b : Basis ι R A)
    (T : A →ₗ[R] R) (duality : Function.Surjective (relativePairing T)) :
    Nontrivial (A ⧸ augmentationIdeal A residue) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  refine ⟨⟨Ideal.Quotient.mk _ (b i), 0, ?_⟩⟩
  intro zero
  obtain ⟨v, hv⟩ := duality (b.coord i)
  have killed := specializes_zero_on_ideal residue T (Ideal.Quotient.eq_zero_iff_mem.mp zero) v
  rw [mul_comm, ← relativePairing_apply, hv] at killed
  simp [Basis.coord_apply] at killed

/-- The images of the source basis generate the quotient as a K-vector
space, so Artinianity at the module level is not an extra input. -/
theorem residueQuotient_finite [Finite ι] (residue : R →ₐ[K] K) (b : Basis ι R A) :
    Module.Finite K (A ⧸ augmentationIdeal A residue) := by
  classical
  let _ := Fintype.ofFinite ι
  let J := augmentationIdeal A residue
  let mk := Ideal.Quotient.mk J
  have specialize (r : R) (x : A) : mk (r • x) = residue r • mk x := by
    have same : mk (algebraMap R A r) = mk (algebraMap K A (residue r)) := by
      rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
      have zeros : r - algebraMap K R (residue r) ∈ RingHom.ker residue.toRingHom := by
        change residue (r - algebraMap K R (residue r)) = 0
        simp
      have image := Ideal.mem_map_of_mem (algebraMap R A) zeros
      simpa only [map_sub, IsScalarTower.algebraMap_eq K R A, RingHom.comp_apply] using image
    rw [Algebra.smul_def, map_mul, same]
    rw [Algebra.smul_def]
    rfl
  have all : Submodule.span K (Set.range (mk ∘ b)) = ⊤ := by
    refine top_unique fun q _ => ?_
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [← b.sum_repr x, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [specialize]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  exact ⟨all ▸ Submodule.fg_span (Set.finite_range (mk ∘ b))⟩

end

end KiwiLean.R402.FrobeniusReduction
