module

public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.Algebra.Module.Projective
public import Mathlib.Analysis.Normed.Module.Basic

@[expose] public section

/-!
# R189: begin a lattice basis with a primitive vector

This isolates the adaptation in `PROOF.md` §3. Primitivity is the actual
line saturation used in the proof: every lattice point on the real line
is an integer multiple of the chosen nonzero vector. The quotient is
torsion-free and hence free over ℤ; lifting a quotient basis then fixes
the first basis vector without imposing any bounds on the lifts.

There is no shear, covolume, or Gaussian assertion here.
-/

namespace KiwiLean.R189.PrimitiveBasis

open LinearMap Module Submodule

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Every lattice point on the real line through v is an integer multiple
of v. The nonzeroness of v is supplied separately. -/
def SaturatedLine (L : Submodule ℤ E) (v : L) : Prop :=
  ∀ x : L, (x : E) ∈ Submodule.span ℝ {(v : E)} →
    x ∈ Submodule.span ℤ {v}

/-- A saturated line gives a torsion-free integer quotient. A nonzero
integer scalar can be canceled in the ambient real vector space. -/
theorem torsionFree_quotient {L : Submodule ℤ E} {v : L} (primitive : SaturatedLine L v) :
    Module.IsTorsionFree ℤ (L ⧸ Submodule.span ℤ {v}) := by
  let line := Submodule.span ℤ {v}
  change Module.IsTorsionFree ℤ (L ⧸ line)
  rw [Module.isTorsionFree_iff_smul_eq_zero]
  intro m x annihilated
  by_cases zero : m = 0
  · exact Or.inl zero
  · right
    obtain ⟨y, rfl⟩ := line.mkQ_surjective x
    have multipleInLine : m • y ∈ line := by
      apply (Submodule.Quotient.mk_eq_zero line).mp
      change line.mkQ (m • y) = 0
      rw [map_smul]
      exact annihilated
    obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp multipleInLine
    have ambientEquality : (k : ℝ) • (v : E) = (m : ℝ) • (y : E) := by
      simpa only [Int.cast_smul_eq_zsmul ℝ, Submodule.coe_smul] using
        congrArg (fun z : L => (z : E)) hk
    have onRealLine : (y : E) ∈ Submodule.span ℝ {(v : E)} := by
      refine Submodule.mem_span_singleton.mpr ⟨(m : ℝ)⁻¹ * (k : ℝ), ?_⟩
      rw [mul_smul, ambientEquality, ← mul_smul, inv_mul_cancel₀ (Int.cast_ne_zero.mpr zero),
        one_smul]
    exact (Submodule.Quotient.mk_eq_zero line).mpr (primitive y onRealLine)

/-- Lift the free quotient while retaining the actual distinguished vector
as the image of the first factor's generator. -/
theorem split_primitive_line {L : Submodule ℤ E} [Module.Finite ℤ L] {v : L}
    (nonzero : v ≠ 0) (primitive : SaturatedLine L v) :
    ∃ split : (ℤ × (L ⧸ Submodule.span ℤ {v})) ≃ₗ[ℤ] L, split (1, 0) = v := by
  let line := Submodule.span ℤ {v}
  have quotientTorsionFree : Module.IsTorsionFree ℤ (L ⧸ line) := torsionFree_quotient primitive
  obtain ⟨lift, liftRight⟩ := line.mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr line.mkQ_surjective)
  have reduceLift (x : L ⧸ line) : line.mkQ (lift x) = x := DFunLike.congr_fun liftRight x
  have killsV : line.mkQ v = 0 :=
    (Submodule.Quotient.mk_eq_zero line).mpr (Submodule.mem_span_singleton_self v)
  let combine : ℤ × (L ⧸ line) →ₗ[ℤ] L := (LinearMap.id.smulRight v).coprod lift
  have recordsQuotient (p : ℤ × (L ⧸ line)) : line.mkQ (combine p) = p.2 := by
    obtain ⟨m, q⟩ := p
    change line.mkQ (m • v + lift q) = q
    rw [map_add, map_smul, killsV, smul_zero, zero_add, reduceLift]
  have injective : Function.Injective combine := by
    rintro ⟨m, p⟩ ⟨n, q⟩ equal
    have same := congrArg line.mkQ equal
    rw [recordsQuotient, recordsQuotient] at same
    change p = q at same
    subst q
    change m • v + lift p = n • v + lift p at equal
    have sameAmbient : (m : ℝ) • (v : E) = (n : ℝ) • (v : E) := by
      simpa only [Int.cast_smul_eq_zsmul ℝ, Submodule.coe_smul] using
        congrArg (fun z : L => (z : E)) (add_right_cancel equal)
    have ambientNonzero : (v : E) ≠ 0 := fun h => nonzero (Subtype.ext h)
    exact Prod.ext (Int.cast_injective (smul_left_injective ℝ ambientNonzero sameAmbient)) rfl
  have surjective : Function.Surjective combine := by
    intro x
    let q := line.mkQ x
    have differenceInLine : x - lift q ∈ line := by
      apply (Submodule.Quotient.mk_eq_zero line).mp
      change line.mkQ (x - lift q) = 0
      rw [map_sub, reduceLift]
      exact sub_self _
    obtain ⟨m, hm⟩ := Submodule.mem_span_singleton.mp differenceInLine
    refine ⟨(m, q), ?_⟩
    change m • v + lift q = x
    rw [hm, sub_add_cancel]
  let e := LinearEquiv.ofBijective combine ⟨injective, surjective⟩
  refine ⟨e, ?_⟩
  change (1 : ℤ) • v + lift 0 = v
  rw [one_smul, map_zero, add_zero]

/-- A primitive nonzero vector is the first vector of a lattice basis.
The assumption on L is only finite generation as a ℤ-module. -/
theorem exists_basis_starting_with {L : Submodule ℤ E} [Module.Finite ℤ L] {v : L}
    (nonzero : v ≠ 0) (primitive : SaturatedLine L v) :
    ∃ n : ℕ, ∃ b : Basis (Fin (n + 1)) ℤ L, b 0 = v := by
  let line := Submodule.span ℤ {v}
  have quotientTorsionFree : Module.IsTorsionFree ℤ (L ⧸ line) := torsionFree_quotient primitive
  obtain ⟨split, splitHead⟩ := split_primitive_line nonzero primitive
  obtain ⟨n, quotientBasis⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ) (M := L ⧸ line)
  let productBasis := (Basis.singleton (Fin 1) ℤ).prod quotientBasis
  let indexEquiv : (Fin 1 ⊕ Fin n) ≃ Fin (n + 1) :=
    finSumFinEquiv.trans (finCongr (Nat.add_comm 1 n))
  have headIndex : indexEquiv.symm (0 : Fin (n + 1)) = Sum.inl (0 : Fin 1) := by
    apply indexEquiv.injective
    rw [Equiv.apply_symm_apply]
    apply Fin.ext
    rfl
  let adapted := (productBasis.map split).reindex indexEquiv
  refine ⟨n, adapted, ?_⟩
  rw [show adapted 0 = split (productBasis (indexEquiv.symm 0)) by
    simp only [adapted, Basis.reindex_apply, Basis.map_apply], headIndex]
  have firstProductVector : productBasis (Sum.inl (0 : Fin 1)) = (1, 0) := by
    refine Prod.ext ?_ ?_
    · rw [Basis.prod_apply_inl_fst, Basis.singleton_apply]
    · exact Basis.prod_apply_inl_snd _ _ _
  rw [firstProductVector, splitHead]

end KiwiLean.R189.PrimitiveBasis
