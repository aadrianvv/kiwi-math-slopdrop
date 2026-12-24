module

public import Mathlib.Algebra.Category.ModuleCat.Ext.Baer
public import Mathlib.Algebra.Category.ModuleCat.Ext.Finite
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.Nakayama
public import Mathlib.RingTheory.Regular.Category

/-!
# R402 companion: detection of top injective dimension by the residue field

At the top allowed Ext degree, multiplication by an element of
the maximal ideal outside a smaller prime induces a surjection.
Nakayama forces this top Ext group to vanish. Thus a maximal
cyclic quotient where the top Ext survives must be the residue
field; the remaining step is to show that this ideal is prime.
-/

@[expose] public section

namespace KiwiLean.R402.LocalTopExt

open CategoryTheory Abelian ModuleCat
open scoped Pointwise

universe u

noncomputable section

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

omit [IsNoetherianRing R] in
private theorem subsingleton_of_surjective_smul {M : Type u} [AddCommGroup M] [Module R M]
    [Module.Finite R M] {r : R} (inMax : r ∈ IsLocalRing.maximalIdeal R)
    (onto : Function.Surjective (fun x : M => r • x)) : Subsingleton M := by
  by_contra failure
  let _ : Nontrivial M := not_subsingleton_iff_nontrivial.mp failure
  have equal : (⊤ : Submodule R M) = r • ⊤ := by
    apply le_antisymm
    · intro x _
      obtain ⟨y, rfl⟩ := onto x
      exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨y, Submodule.mem_top, rfl⟩
    · exact le_top
  exact Submodule.top_ne_pointwise_smul_of_mem_jacobson_annihilator
    (IsLocalRing.maximalIdeal_le_jacobson (Module.annihilator R M) inMax) equal

omit [IsNoetherianRing R] in
private theorem nonmaximal_has_parameter (p : Ideal R) (proper : p ≠ ⊤)
    (notMax : p ≠ IsLocalRing.maximalIdeal R) :
    ∃ r : R, r ∈ IsLocalRing.maximalIdeal R ∧ r ∉ p := by
  have sub := IsLocalRing.le_maximalIdeal proper
  have notReverse : ¬ IsLocalRing.maximalIdeal R ≤ p :=
    fun reverse => notMax (le_antisymm sub reverse)
  exact Set.not_subset.mp notReverse

/-- A smaller prime cannot see the top injective degree. The short
exact scalar sequence on its quotient induces surjectivity in the
top Ext degree; then Nakayama applies. -/
theorem topExt_nonmaximal_prime_zero (M : ModuleCat.{u} R) [Module.Finite R M]
    (n : ℕ) (bound : HasInjectiveDimensionLE M n)
    (p : Ideal R) [p.IsPrime] (notMax : p ≠ IsLocalRing.maximalIdeal R) :
    Subsingleton (Ext (ModuleCat.of R (R ⧸ p)) M n) := by
  obtain ⟨r, inMax, outside⟩ := nonmaximal_has_parameter p Ideal.IsPrime.ne_top' notMax
  let N := ModuleCat.of R (R ⧸ p)
  have regular : IsSMulRegular N r := by
    change Function.Injective (fun x : R ⧸ p => Ideal.Quotient.mk p r * x)
    exact mul_right_injective₀ (fun zero => outside (Ideal.Quotient.eq_zero_iff_mem.mp zero))
  let S := N.smulShortComplex r
  have short : S.ShortExact := regular.smulShortComplex_shortExact
  have vanish : Subsingleton (Ext S.X₃ M (1 + n)) :=
    bound.subsingleton M (n + 1) (1 + n) (by omega) S.X₃
  apply subsingleton_of_surjective_smul inMax
  intro e
  obtain ⟨b, image⟩ := Ext.contravariant_sequence_exact₁ short M e
    (rfl : 1 + n = 1 + n) (vanish.elim _ _)
  change Ext N M n at b
  change (Ext.mk₀ (r • 𝟙 N)).comp b (zero_add n) = e at image
  rw [Ext.mk₀_smul (R := R), Ext.smul_comp, Ext.mk₀_id_comp] at image
  exact ⟨b, image⟩

omit [IsLocalRing R] [IsNoetherianRing R] in
private theorem ext_subsingleton_of_linearEquiv {U V : Type u} [AddCommGroup U] [AddCommGroup V]
    [Module R U] [Module R V] (M : ModuleCat.{u} R) (n : ℕ) (e : U ≃ₗ[R] V)
    (vanish : Subsingleton (Ext (ModuleCat.of R U) M n)) :
    Subsingleton (Ext (ModuleCat.of R V) M n) := by
  let iso : ModuleCat.of R U ≅ ModuleCat.of R V := e.toModuleIso
  exact (((extFunctor n).mapIso iso.symm.op).app M).addCommGroupIsoToAddEquiv.subsingleton_congr.mp vanish

omit [IsLocalRing R] [IsNoetherianRing R] in
/-- Multiplying by one factor of a witness to nonprimality realizes
the cyclic module as an extension of two strictly smaller cyclic
modules. Their annihilator ideals strictly contain the given ideal. -/
private theorem topExt_of_larger_ideals_of_nonprime (M : ModuleCat.{u} R) (n : ℕ)
    (I : Ideal R) (r s : R) (rOutside : r ∉ I) (sOutside : s ∉ I)
    (product : r * s ∈ I)
    (larger : ∀ J : Ideal R, I < J → Subsingleton (Ext (ModuleCat.of R (R ⧸ J)) M n)) :
    Subsingleton (Ext (ModuleCat.of R (R ⧸ I)) M n) := by
  let μ : (R ⧸ I) →ₗ[R] (R ⧸ I) := LinearMap.lsmul R (R ⧸ I) r
  let L := μ.range
  let toLeft : R →ₗ[R] L := μ.rangeRestrict.comp I.mkQ
  let toRight : R →ₗ[R] ((R ⧸ I) ⧸ L) := L.mkQ.comp I.mkQ
  let J : Ideal R := toLeft.ker
  let K : Ideal R := toRight.ker
  have inJ : I ≤ J := by
    intro x hx
    change μ.rangeRestrict (I.mkQ x) = 0
    have mkZero : I.mkQ x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hx
    rw [mkZero, map_zero]
  have inK : I ≤ K := by
    intro x hx
    change L.mkQ (I.mkQ x) = 0
    have mkZero : I.mkQ x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hx
    rw [mkZero, map_zero]
  have sJ : s ∈ J := by
    change toLeft s = 0
    apply Subtype.ext
    change Ideal.Quotient.mk I r * Ideal.Quotient.mk I s = 0
    rw [← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr product
  have rK : r ∈ K := by
    change L.mkQ (I.mkQ r) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    refine ⟨I.mkQ 1, ?_⟩
    change r • (I.mkQ 1) = I.mkQ r
    rw [← I.mkQ.map_smul, smul_eq_mul, mul_one]
  have greaterJ : I < J := lt_of_le_of_ne inJ (fun equal => sOutside (equal ▸ sJ))
  have greaterK : I < K := lt_of_le_of_ne inK (fun equal => rOutside (equal ▸ rK))
  let leftEquiv : (R ⧸ J) ≃ₗ[R] L :=
    toLeft.quotKerEquivOfSurjective (μ.surjective_rangeRestrict.comp I.mkQ_surjective)
  let rightEquiv : (R ⧸ K) ≃ₗ[R] ((R ⧸ I) ⧸ L) :=
    toRight.quotKerEquivOfSurjective (L.mkQ_surjective.comp I.mkQ_surjective)
  let S := ModuleCat.shortComplexOfCompEqZero L.subtype L.mkQ
    (LinearMap.exact_subtype_mkQ L).linearMap_comp_eq_zero
  have short : S.ShortExact := ModuleCat.shortComplex_shortExact S
    (LinearMap.exact_subtype_mkQ L) L.subtype_injective L.mkQ_surjective
  have leftZero : Subsingleton (Ext S.X₁ M n) :=
    ext_subsingleton_of_linearEquiv M n leftEquiv (larger J greaterJ)
  have rightZero : Subsingleton (Ext S.X₃ M n) :=
    ext_subsingleton_of_linearEquiv M n rightEquiv (larger K greaterK)
  apply subsingleton_of_forall_eq 0
  intro e
  obtain ⟨pre, image⟩ := Ext.contravariant_sequence_exact₂ short M e (leftZero.elim _ _)
  rw [← image, rightZero.elim pre 0, Ext.comp_zero]

/-- If the top Ext of the residue field vanishes, the top Ext of
every cyclic quotient vanishes, by Noetherian induction. -/
theorem topExt_quotient_zero_of_residue_zero (M : ModuleCat.{u} R) [Module.Finite R M]
    (n : ℕ) (bound : HasInjectiveDimensionLE M n)
    (residueZero : Subsingleton (Ext (ModuleCat.of R (R ⧸ IsLocalRing.maximalIdeal R)) M n))
    (I : Ideal R) : Subsingleton (Ext (ModuleCat.of R (R ⧸ I)) M n) := by
  classical
  refine (wellFounded_gt (α := Ideal R)).induction
    (C := fun J : Ideal R => Subsingleton (Ext (ModuleCat.of R (R ⧸ J)) M n)) I ?_
  intro p ih
  by_cases max : p = IsLocalRing.maximalIdeal R
  · subst p
    exact residueZero
  by_cases full : p = ⊤
  · have zeroQ : Subsingleton (R ⧸ p) := Submodule.Quotient.subsingleton_iff.mpr full
    let N := ModuleCat.of R (R ⧸ p)
    have zeroId : 𝟙 N = 0 := (ModuleCat.isZero_iff_subsingleton.mpr zeroQ).eq_of_src _ _
    apply subsingleton_of_forall_eq 0
    intro e
    change e = (0 : Ext N M n)
    calc
      e = (Ext.mk₀ (𝟙 N)).comp e (zero_add n) := (Ext.mk₀_id_comp e).symm
      _ = 0 := by rw [zeroId, Ext.mk₀_zero, Ext.zero_comp]
  by_cases prime : p.IsPrime
  · let _ : p.IsPrime := prime
    exact topExt_nonmaximal_prime_zero M n bound p max
  · obtain ⟨r, s, hr, hs, prod⟩ : ∃ r s : R, r ∉ p ∧ s ∉ p ∧ r * s ∈ p := by
      by_contra noWitness
      apply prime
      refine ⟨full, ?_⟩
      intro a b prod
      by_contra neither
      exact noWitness ⟨a, b, (not_or.mp neither).1, (not_or.mp neither).2, prod⟩
    exact topExt_of_larger_ideals_of_nonprime M n p r s hr hs prod (fun J greater => ih J greater)

/-- The actual residue field detects the top allowed injective
degree of any finite module over a Noetherian local ring. -/
theorem lower_injective_bound_of_residue_topExt_zero (M : ModuleCat.{u} R) [Module.Finite R M]
    (n : ℕ) (bound : HasInjectiveDimensionLE M n)
    (residueZero : Subsingleton (Ext (ModuleCat.of R (R ⧸ IsLocalRing.maximalIdeal R)) M n)) :
    HasInjectiveDimensionLT M n := by
  apply ModuleCat.hasInjectiveDimensionLT_of_quotients M n
  intro I
  exact ext_subsingleton_of_linearEquiv M n (Shrink.linearEquiv R (R ⧸ I)).symm
    (topExt_quotient_zero_of_residue_zero M n bound residueZero I)

end
end KiwiLean.R402.LocalTopExt
