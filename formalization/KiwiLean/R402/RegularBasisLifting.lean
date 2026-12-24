module

public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.RingTheory.Finiteness.Nakayama
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.Algebra.Module.Torsion.Basic

/-!
# Lifting injectivity through a regular sequence

For a surjection from a finite torsion-free module over a Noetherian
domain, a regular sequence on the target makes the kernel inject into
the source after reduction. If the reduced surjection is injective,
the kernel equals its multiple by the proper sequence ideal. The
determinant trick gives one element of that ideal acting as the
identity on the kernel, and torsion-freeness forces the kernel to vanish.
-/

@[expose] public section

open Function LinearMap RingTheory.Sequence
open scoped Pointwise

namespace KiwiLean.R402.RegularBasisLifting

universe u v w

variable {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]
variable {M : Type v} [AddCommGroup M] [Module R M] [Module.Finite R M]
  [Module.IsTorsionFree R M]
variable {N : Type w} [AddCommGroup N] [Module R N]

/-- The quotient-injectivity criterion without requiring the proper ideal to
lie in the Jacobson radical. This is useful for a global polynomial ring. -/
theorem injective_of_regular_reduced_injective (f : M →ₗ[R] N) (onto : Surjective f)
    {xs : List R} (regular : IsWeaklyRegular N xs) (proper : Ideal.ofList xs ≠ ⊤)
    (reduced : Injective ((Ideal.ofList xs • ⊤ : Submodule R M).mapQ
      (Ideal.ofList xs • ⊤ : Submodule R N) f (Submodule.smul_top_le_comap_smul_top _ _))) :
    Injective f := by
  let I := Ideal.ofList xs
  let V := LinearMap.ker f
  let j : V →ₗ[R] M := V.subtype
  have exact_zero : Function.Exact (0 : M →ₗ[R] V) j := by
    rw [LinearMap.exact_iff, LinearMap.range_zero, LinearMap.ker_eq_bot]
    exact Subtype.val_injective
  have exact_kernel : Function.Exact j f := by
    rw [LinearMap.exact_iff, Submodule.range_subtype]
  have reduced_exact := map_first_exact_on_four_term_right_exact_of_isSMulRegular_last
    exact_zero exact_kernel onto regular
  have reduced_subtype : Injective ((I • ⊤ : Submodule R V).mapQ
    (I • ⊤ : Submodule R M) j (Submodule.smul_top_le_comap_smul_top _ _)) := by
    apply LinearMap.ker_eq_bot.mp
    rw [reduced_exact.linearMap_ker_eq, Submodule.mapQ_zero, LinearMap.range_zero]
  have ker_le : V ≤ I • V := by
    intro m hm
    let v : V := ⟨m,hm⟩
    have inSource : (Submodule.mkQ (I • ⊤ : Submodule R M)) m = 0 := by
      apply reduced
      rw [map_zero]
      change (I • ⊤ : Submodule R M).mapQ (I • ⊤ : Submodule R N)
        f _ (Submodule.Quotient.mk m) = 0
      rw [Submodule.mapQ_apply]
      change (Submodule.mkQ (I • ⊤ : Submodule R N)) (f m) = 0
      rw [show f m = 0 from hm, map_zero]
    have inKernel : (Submodule.mkQ (I • ⊤ : Submodule R V)) v = 0 := by
      apply reduced_subtype
      rw [map_zero]
      change (I • ⊤ : Submodule R V).mapQ (I • ⊤ : Submodule R M)
        j _ (Submodule.Quotient.mk v) = 0
      rw [Submodule.mapQ_apply]
      exact inSource
    have mem : v ∈ (I • ⊤ : Submodule R V) :=
      (Submodule.Quotient.mk_eq_zero _).mp inKernel
    have mapped := Submodule.mem_map_of_mem (f := j) mem
    rwa [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype] at mapped
  obtain ⟨r, hri, acts⟩ :=
    Submodule.exists_mem_and_smul_eq_self_of_fg_of_le_smul I V (IsNoetherian.noetherian V) ker_le
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro m hm
  have r_ne : r ≠ 1 := fun e => proper (I.eq_top_iff_one.mpr (e ▸ hri))
  have zero : (r-1) • m = 0 := by rw [sub_smul, acts m hm, one_smul, sub_self]
  rw [Submodule.mem_bot]
  exact (smul_eq_zero.mp zero).resolve_left (sub_ne_zero.mpr r_ne)

end KiwiLean.R402.RegularBasisLifting
