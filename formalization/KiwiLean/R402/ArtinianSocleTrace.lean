module

public import KiwiLean.R402.ArtinianSocle
public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.LinearAlgebra.PerfectPairing.Basic

@[expose] public section

/-!
# Perfect multiplication pairing in the Artinian special fiber

Choose a ground-field linear functional taking value 1 on a nonzero
socle element. Every nonzero x admits a multiplier carrying x to
that element: first multiply into the actual socle, then use its
simplicity. Hence the multiplication form separates; commutativity
and finite dimension turn it into a perfect pairing.
-/

namespace KiwiLean.R402.ArtinianSocleTrace

open Function Set
open ArtinianSocle

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A]

/-- The pairing is actual ring multiplication followed by the trace functional. -/
def multiplicationPairing (τ : A →ₗ[k] k) : A →ₗ[k] A →ₗ[k] k :=
  (LinearMap.mul k A).compr₂ τ

@[simp] theorem multiplicationPairing_apply (τ : A →ₗ[k] k) (x y : A) :
    multiplicationPairing τ x y = τ (x * y) := rfl

theorem isPerfPair_of_separates [Module.Finite k A] (τ : A →ₗ[k] k)
    (separates : ∀ x : A, x ≠ 0 → ∃ y : A, τ (x * y) ≠ 0) :
    (multiplicationPairing τ).IsPerfPair := by
  have left : Injective (multiplicationPairing τ) := by
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm ?_ bot_le
    intro x hx
    apply (Submodule.mem_bot k).mpr
    by_contra nz
    obtain ⟨y, hy⟩ := separates x nz
    have e : multiplicationPairing τ x = 0 := LinearMap.mem_ker.mp hx
    exact hy (by simpa using DFunLike.congr_fun e y)
  have symmetric : (multiplicationPairing τ).flip = multiplicationPairing τ := by
    ext x y
    simp only [LinearMap.flip_apply, multiplicationPairing_apply, mul_comm]
  exact LinearMap.IsPerfPair.of_injective left (by rwa [symmetric])

variable [IsLocalRing A] [Module.Finite k A]

private theorem exists_perfect_trace_of_reaches_socle_generator
    {s : A} (sne : s ≠ 0)
    (reaches : ∀ u ∈ socle A, u ≠ 0 → ∃ b : A, b * u = s) :
    ∃ τ : A →ₗ[k] k, (∀ x : A, x ≠ 0 → ∃ y : A, τ (x * y) ≠ 0) ∧
      (multiplicationPairing τ).IsPerfPair := by
  obtain ⟨τ, hτ⟩ := Module.Projective.exists_dual_eq_one k sne
  have separates (x : A) (hx : x ≠ 0) : ∃ y : A, τ (x * y) ≠ 0 := by
    obtain ⟨y, hy, hS⟩ := exists_nonzero_socle_multiple_of_nilpotent
      (maximalIdeal_nilpotent_of_finite k (A := A)) hx
    obtain ⟨b, hb⟩ := reaches (y * x) hS hy
    refine ⟨b * y, ?_⟩
    have product : x * (b * y) = s := by rw [← hb]; ac_rfl
    rw [product, hτ]
    exact one_ne_zero
  exact ⟨τ, separates, isPerfPair_of_separates τ separates⟩

/-- A finite Artinian special fiber with intrinsic self-injectivity
has a perfect ground-field multiplication trace. Unlike the
one-dimensional-socle statement over k, this needs no residue splitting. -/
theorem exists_perfect_trace_of_selfInjective [Module.Injective A A] :
    ∃ τ : A →ₗ[k] k, (∀ x : A, x ≠ 0 → ∃ y : A, τ (x * y) ≠ 0) ∧
      (multiplicationPairing τ).IsPerfPair := by
  obtain ⟨s, hprod, hsProd⟩ := exists_nonzero_socle_multiple_of_nilpotent
    (maximalIdeal_nilpotent_of_finite k (A := A)) (one_ne_zero : (1 : A) ≠ 0)
  have hs : s ∈ socle A := by simpa using hsProd
  have sn : s ≠ 0 := by simpa using hprod
  exact exists_perfect_trace_of_reaches_socle_generator sn
    (fun _ hu hun => exists_mul_eq_of_selfInjective hu hun hs)

/-- Equivalent input route for an explicitly given one-dimensional
ground-field socle. This version uses no module injectivity hypothesis. -/
theorem exists_perfect_trace_of_socle_finrank_one
    (hS : Module.finrank k ((socle A : Submodule A A).restrictScalars k) = 1) :
    ∃ τ : A →ₗ[k] k, (∀ x : A, x ≠ 0 → ∃ y : A, τ (x * y) ≠ 0) ∧
      (multiplicationPairing τ).IsPerfPair := by
  obtain ⟨s, hprod, hsProd⟩ := exists_nonzero_socle_multiple_of_nilpotent
    (maximalIdeal_nilpotent_of_finite k (A := A)) (one_ne_zero : (1 : A) ≠ 0)
  have hs : s ∈ socle A := by simpa using hsProd
  have sn : s ≠ 0 := by simpa using hprod
  apply exists_perfect_trace_of_reaches_socle_generator sn
  intro u hu hun
  let S := (socle A : Submodule A A).restrictScalars k
  have uIn : u ∈ S := hu
  have uNZ : (⟨u, uIn⟩ : S) ≠ 0 := fun e => hun (congrArg Subtype.val e)
  obtain ⟨b, hb⟩ := exists_smul_eq_of_finrank_eq_one hS uNZ (⟨s, hs⟩ : S)
  have hb' : b • u = s := congrArg (fun v : S => (v : A)) hb
  exact ⟨algebraMap k A b, by simpa only [Algebra.smul_def] using hb'⟩

end KiwiLean.R402.ArtinianSocleTrace
