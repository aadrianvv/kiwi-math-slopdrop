module

public import KiwiLean.R402.LocalTopExt
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.RingTheory.Depth.Basic
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization
public import Mathlib.RingTheory.KrullDimension.Zero
public import Mathlib.RingTheory.SimpleModule.Basic

/-!
# R402 companion: the depth-zero local base

If a Noetherian local ring has depth zero, its residue field embeds
in the ring. A finite self-injective dimension must then be zero:
the residue embedding and the projectivity of the middle term kill
each proposed positive top Ext group. Finally, a minimal prime is
associated; hence if the ring is self-injective then every minimal
prime is its maximal ideal.
-/

@[expose] public section

namespace KiwiLean.R402.DepthZeroSelfInjective

open CategoryTheory Abelian ModuleCat

universe u

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

omit [IsNoetherianRing R] in
private theorem residue_embeds_of_depth_zero
    (zeroDepth : IsLocalRing.depth (ModuleCat.of R R) = 0) :
    ∃ f : (R ⧸ IsLocalRing.maximalIdeal R) →ₗ[R] R, Function.Injective f := by
  let k := R ⧸ IsLocalRing.maximalIdeal R
  change (ModuleCat.of R (Shrink.{u} k)).depth (ModuleCat.of R R) = 0 at zeroDepth
  have depth' : (ModuleCat.of R k).depth (ModuleCat.of R R) = 0 :=
    (ModuleCat.depth_eq_of_iso_left (ModuleCat.of R R)
      (Shrink.linearEquiv R k).toModuleIso).symm.trans zeroDepth
  let _ : Nontrivial (k →ₗ[R] R) :=
    (ModuleCat.depth_eq_zero_iff_nontrivial_linearMap (ModuleCat.of R k)
      (ModuleCat.of R R)).mp depth'
  let _ : IsSimpleModule R k := (isSimpleModule_iff_isCoatom (m := IsLocalRing.maximalIdeal R)).mpr
    (show (IsLocalRing.maximalIdeal R).IsMaximal from inferInstance).1
  obtain ⟨f, nonzero⟩ := exists_ne (0 : k →ₗ[R] R)
  exact ⟨f, LinearMap.injective_of_ne_zero nonzero⟩

/-- With a residue-field embedding, any finite self-injective bound can
be lowered to zero. The cyclic Ext detection lemma supplies the decrease. -/
theorem self_injective_of_residue_embedding (n : ℕ)
    (bound : HasInjectiveDimensionLE (ModuleCat.of R R) n)
    (f : (R ⧸ IsLocalRing.maximalIdeal R) →ₗ[R] R) (injective : Function.Injective f) :
    Injective (ModuleCat.of R R) := by
  induction n with
  | zero => exact (injective_iff_hasInjectiveDimensionLE_zero (ModuleCat.of R R)).mpr bound
  | succ n ih =>
    let C := ModuleCat.of R R
    let S := ModuleCat.shortComplexOfCompEqZero f f.range.mkQ
      f.exact_map_mkQ_range.linearMap_comp_eq_zero
    have short : S.ShortExact := ModuleCat.shortComplex_shortExact S
      f.exact_map_mkQ_range injective f.range.mkQ_surjective
    have higher : Subsingleton (Ext S.X₃ C (1 + (n + 1))) :=
      bound.subsingleton C (n + 2) (1 + (n + 1)) (by omega) S.X₃
    have residueZero : Subsingleton (Ext S.X₁ C (n + 1)) := by
      apply subsingleton_of_forall_eq 0
      intro e
      obtain ⟨preimage, relation⟩ := Ext.contravariant_sequence_exact₁ short C e
        (rfl : 1 + (n + 1) = _) (higher.elim _ _)
      change Ext C C (n + 1) at preimage
      have zeroPreimage : preimage = 0 := Ext.eq_zero_of_projective preimage
      rw [zeroPreimage, Ext.comp_zero] at relation
      exact relation.symm
    exact ih (LocalTopExt.lower_injective_bound_of_residue_topExt_zero C (n + 1) bound
      residueZero)

/-- The actual local depth zero and any finite self-injective dimension
give injectivity, not just another finite bound. -/
theorem self_injective_of_depth_zero (zeroDepth : IsLocalRing.depth (ModuleCat.of R R) = 0)
    (n : ℕ) (bound : HasInjectiveDimensionLE (ModuleCat.of R R) n) :
    Injective (ModuleCat.of R R) := by
  obtain ⟨f, injective⟩ := residue_embeds_of_depth_zero zeroDepth
  exact self_injective_of_residue_embedding n bound f injective

/-- A self-injective Noetherian local ring is zero dimensional:
every minimal prime is associated and a smaller prime has no top Ext. -/
theorem dimension_zero_of_self_injective (injective : Injective (ModuleCat.of R R)) :
    ringKrullDim R = 0 := by
  apply ringKrullDimZero_iff_ringKrullDim_eq_zero.mp
  apply Ring.krullDimLE_zero_iff_forall_minimalPrimes_isMaximal.mpr
  intro p minimal
  have associated : p ∈ associatedPrimes R R :=
    Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes R R (by
      rw [Module.annihilator_eq_bot.mpr inferInstance]
      exact minimal)
  obtain ⟨prime, f, fInjective⟩ :=
    (isAssociatedPrime_iff_exists_injective_linearMap p R).mp associated
  let _ : p.IsPrime := prime
  by_contra notMaximal
  have notMax : p ≠ IsLocalRing.maximalIdeal R :=
    fun equal => notMaximal (equal.symm ▸ inferInstanceAs (IsLocalRing.maximalIdeal R).IsMaximal)
  let N := ModuleCat.of R (R ⧸ p)
  let M := ModuleCat.of R R
  have extZero : Subsingleton (Ext N M 0) := LocalTopExt.topExt_nonmaximal_prime_zero M 0
    ((injective_iff_hasInjectiveDimensionLE_zero M).mp injective) p notMax
  let zeroHom : Subsingleton (N ⟶ M) :=
    Ext.addEquiv₀.subsingleton_congr.mp extZero
  have fZero : f = 0 := by
    have equal : (ModuleCat.ofHom f : N ⟶ M) = 0 := zeroHom.elim _ _
    exact congrArg (ModuleCat.homLinearEquiv (S := R)) equal
  exact zero_ne_one (fInjective (by rw [fZero]; simp))

end KiwiLean.R402.DepthZeroSelfInjective
