module

public import Mathlib.Algebra.Module.Injective
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.RingTheory.HopkinsLevitzki
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

@[expose] public section

/-!
# The actual socle of a self-injective Artinian local ring

The socle is the annihilator of the maximal ideal. The last nonzero
power of the maximal ideal acting on a nonzero element meets the socle
nontrivially. For a nonzero socle element s, multiplication by s has
kernel the maximal ideal. Thus any t in the socle defines a linear map
A·s → A sending s to t. Self-injectivity extends it to multiplication
by a single element of A, proving the socle is simple. When the residue
field is the ground field this gives the literal one-dimensional socle.
-/

namespace KiwiLean.R402.ArtinianSocle

open Function Set

variable (A : Type*) [CommRing A] [IsLocalRing A]

/-- The genuine annihilator of the maximal ideal of the local ring. -/
def socle : Ideal A := (IsLocalRing.maximalIdeal A : Submodule A A).annihilator

variable {A}

theorem mem_socle_iff {x : A} :
    x ∈ socle A ↔ ∀ r ∈ IsLocalRing.maximalIdeal A, r * x = 0 := by
  simpa only [socle, smul_eq_mul, mul_comm x] using
    (Submodule.mem_annihilator (N := (IsLocalRing.maximalIdeal A : Submodule A A)) (r := x))

/-- In a local ring with nilpotent maximal ideal every nonzero principal
ideal contains a nonzero socle element, obtained by multiplication. -/
theorem exists_nonzero_socle_multiple_of_nilpotent
    (nilpotent : IsNilpotent (IsLocalRing.maximalIdeal A)) {x : A} (hx : x ≠ 0) :
    ∃ y : A, y * x ≠ 0 ∧ y * x ∈ socle A := by
  let m := IsLocalRing.maximalIdeal A
  let kills : ℕ → Prop := fun n => ∀ y ∈ m ^ n, y * x = 0
  classical
  obtain ⟨N, nil⟩ := nilpotent
  have eventually : ∃ n, kills n := by
    refine ⟨N, ?_⟩
    have h : m ^ N = ⊥ := nil
    intro y hy
    rw [h, Ideal.mem_bot] at hy
    rw [hy, zero_mul]
  have first := Nat.find_spec eventually
  cases hindex : Nat.find eventually with
  | zero =>
    rw [hindex] at first
    exact (hx (by simpa using first 1 (by simp [Ideal.one_eq_top]))).elim
  | succ n =>
    rw [hindex] at first
    have smaller : n < Nat.find eventually := by rw [hindex]; exact Nat.lt_succ_self n
    have before : ¬ kills n := Nat.find_min eventually smaller
    change ¬ ∀ y ∈ m ^ n, y * x = 0 at before
    push Not at before
    obtain ⟨y, hy, hn⟩ := before
    refine ⟨y, hn, mem_socle_iff.mpr ?_⟩
    intro r hr
    have mulMem : r * y ∈ m ^ n.succ := by
      rw [pow_succ']
      exact Ideal.mul_mem_mul hr hy
    rw [← mul_assoc]
    exact first _ mulMem

/-- A finite-dimensional local algebra has nilpotent maximal ideal,
so no separate nilpotence certificate is needed at the special fiber. -/
theorem maximalIdeal_nilpotent_of_finite (k : Type*) [Field k] [Algebra k A] [Module.Finite k A] :
    IsNilpotent (IsLocalRing.maximalIdeal A) := by
  let : IsArtinianRing A := isArtinian_of_tower k (inferInstance : IsArtinian k A)
  exact (isArtinianRing_iff_isNilpotent_maximalIdeal A).mp inferInstance

/-- A nonzero socle element is annihilated by exactly the maximal ideal:
an additional annihilator would be a unit. -/
theorem ker_mulRight_of_nonzero_socle {s : A} (hs : s ∈ socle A) (hne : s ≠ 0) :
    LinearMap.ker (LinearMap.mulRight A s) = (IsLocalRing.maximalIdeal A : Submodule A A) := by
  ext r
  change r * s = 0 ↔ r ∈ IsLocalRing.maximalIdeal A
  refine ⟨fun h => ?_, fun hr => mem_socle_iff.mp hs _ hr⟩
  by_contra hr
  have u := IsLocalRing.notMem_maximalIdeal.mp hr
  rcases u with ⟨u, rfl⟩
  have e := congrArg (fun z : A => (↑u⁻¹ : A) * z) h
  exact hne (by simpa [← mul_assoc] using e)

/-- Actual self-injectivity makes every nonzero socle element a generator.
There is no need to assume the residue field is the ground field here. -/
theorem exists_mul_eq_of_selfInjective [Module.Injective A A]
    {s t : A} (hs : s ∈ socle A) (sne : s ≠ 0) (ht : t ∈ socle A) :
    ∃ b : A, b * s = t := by
  let fs : A →ₗ[A] A := LinearMap.mulRight A s
  let ft : A →ₗ[A] A := LinearMap.mulRight A t
  have kers : LinearMap.ker fs ≤ LinearMap.ker ft := by
    rw [ker_mulRight_of_nonzero_socle hs sne]
    exact fun r hr => LinearMap.mem_ker.mpr (mem_socle_iff.mp ht r hr)
  let g : LinearMap.range fs →ₗ[A] A :=
    ((LinearMap.ker fs).liftQ ft kers).comp fs.quotKerEquivRange.symm.toLinearMap
  let v : LinearMap.range fs := ⟨fs 1, ⟨1, rfl⟩⟩
  have gv : g v = t := by
    change ((LinearMap.ker fs).liftQ ft kers) (fs.quotKerEquivRange.symm v) = t
    have hv : fs.quotKerEquivRange.symm v = (LinearMap.ker fs).mkQ 1 :=
      LinearMap.quotKerEquivRange_symm_apply_image fs 1 v.property
    rw [hv]
    change ((LinearMap.ker fs).liftQ ft kers) (Submodule.Quotient.mk 1) = t
    rw [Submodule.liftQ_apply]
    simp [ft]
  obtain ⟨E, factor⟩ := Module.Injective.out (LinearMap.range fs).subtype Subtype.val_injective g
  have Es : E s = t := by simpa [v, fs] using (factor v).trans gv
  have scalar : E s = s * E 1 := by
    simpa only [smul_eq_mul, mul_one] using E.map_smul s 1
  exact ⟨E 1, (mul_comm _ _).trans (scalar.symm.trans Es)⟩

/-- In the connected-residue case the nonzero socle is one-dimensional
over the ground field. The residue augmentation is the actual algebra
map to the field; surjectivity and its kernel follow automatically. -/
theorem socle_finrank_one_of_selfInjective (k : Type*) [Field k] [Algebra k A]
    [Module.Finite k A] [Module.Injective A A] (ε : A →ₐ[k] k) :
    Module.finrank k ((socle A : Submodule A A).restrictScalars k) = 1 := by
  obtain ⟨s, hprod, hsProd⟩ := exists_nonzero_socle_multiple_of_nilpotent
    (maximalIdeal_nilpotent_of_finite k (A := A)) (one_ne_zero : (1 : A) ≠ 0)
  have hs : s ∈ socle A := by simpa using hsProd
  have sn : s ≠ 0 := by simpa using hprod
  have ker : RingHom.ker ε.toRingHom = IsLocalRing.maximalIdeal A :=
    IsLocalRing.ker_eq_maximalIdeal _ (fun u => ⟨algebraMap k A u, ε.commutes u⟩)
  let S := (socle A : Submodule A A).restrictScalars k
  have sp : Submodule.span k {s} = S := by
    apply le_antisymm
    · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hs)
    · intro t ht
      obtain ⟨b, hb⟩ := exists_mul_eq_of_selfInjective hs sn ht
      have hm : b - algebraMap k A (ε b) ∈ IsLocalRing.maximalIdeal A := by
        rw [← ker, RingHom.mem_ker, map_sub]
        change ε b - ε (algebraMap k A (ε b)) = 0
        simp
      refine Submodule.mem_span_singleton.mpr ⟨ε b, ?_⟩
      have annihilates := mem_socle_iff.mp hs _ hm
      rw [sub_mul, hb, sub_eq_zero] at annihilates
      simpa only [Algebra.smul_def] using annihilates.symm
  change Module.finrank k S = 1
  rw [← sp, finrank_span_singleton sn]

end KiwiLean.R402.ArtinianSocle
