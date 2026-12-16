import KiwiLean.R403RieszBasis
/-! # Grouping square-summable coefficients in layers

The coefficient space indexed by ι × κ is grouped in κ-indexed ℓ²
blocks. The same bounded synthesis isomorphism may then be applied to
each block with no change in operator norm bound.
-/

set_option autoImplicit false

open Set Filter MeasureTheory Module
open scoped ENNReal lp Classical Topology ComplexInnerProductSpace Real ComplexConjugate

noncomputable section
namespace KiwiLean.R403.Riesz


variable {ι κ F G : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G]

lemma impulse_eq_single [DecidableEq ι] (i : ι) :
    impulse i = lp.single 2 i (1 : ℂ) := by
  refine lp.ext (funext fun j => ?_)
  by_cases h : j = i
  · subst j
    simp [impulse]
  · simp [impulse, h]

/-- Indexing first by height frequency and then by base frequency. -/
theorem regroup :
    ∃ B : ℓ²(ι × κ, ℂ) ≃L[ℂ] ℓ²(κ, ℓ²(ι, ℂ)),
      ∀ i j, B (impulse (i,j)) = lp.single 2 j (impulse i) := by
  let e := fun p : ι × κ => (lp.single 2 p.2 (impulse p.1) : ℓ²(κ, ℓ²(ι, ℂ)))
  have he (i j) (x : ℓ²(κ, ℓ²(ι, ℂ))) : ⟪e (i,j), x⟫ = x j i := by
    unfold e impulse
    rw [lp.inner_single_left, lp.inner_single_left, RCLike.inner_apply', map_one, one_mul]
  have ho : Orthonormal ℂ e := by
    apply orthonormal_iff_ite.mpr
    rintro ⟨i,j⟩ ⟨k,l⟩
    rw [he]
    by_cases h : j = l
    · subst l
      by_cases h' : i = k
      · subst k
        simp [e, impulse]
      · simp [e, impulse, h']
    · simp [e, h]
  have ht : (Submodule.span ℂ (range e))ᗮ = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    change x = 0
    refine lp.ext (funext fun j => lp.ext (funext fun i => ?_))
    change x j i = 0
    rw [← he]
    exact (Submodule.mem_orthogonal _ _).mp hx _ (Submodule.subset_span (mem_range_self _))
  let b := HilbertBasis.mkOfOrthogonalEqBot ho ht
  refine ⟨b.repr.symm.toContinuousLinearEquiv, fun i j => ?_⟩
  change b.repr.symm (impulse (i,j)) = _
  rw [impulse_eq_single, HilbertBasis.repr_symm_single]
  exact congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot ho ht) (i,j)

private def moveBlock (T : F →L[ℂ] G) (x : ℓ²(κ, F)) : ℓ²(κ, G) :=
  ⟨fun i => T (x i), (lp.memℓp (‖T‖ • x)).mono' fun i => by
    rw [lp.coeFn_smul, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (norm_nonneg _)]
    exact T.le_opNorm _⟩

private def blockMap (T : F →L[ℂ] G) : ℓ²(κ, F) →L[ℂ] ℓ²(κ, G) :=
  let L : ℓ²(κ, F) →ₗ[ℂ] ℓ²(κ, G) := {
    toFun := moveBlock T
    map_add' := fun x y => lp.ext (funext fun i => map_add T (x i) (y i))
    map_smul' := fun c x => lp.ext (funext fun i => map_smul T c (x i)) }
  L.mkContinuous ‖T‖ fun x => by
    apply le_trans (b := ‖‖T‖ • x‖)
    · apply lp.norm_mono two_ne_zero
      intro i
      rw [lp.coeFn_smul, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (norm_nonneg _)]
      exact T.le_opNorm _
    · rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _)]

def blockEquiv [CompleteSpace F] [CompleteSpace G] (T : F ≃L[ℂ] G) :
    ℓ²(κ, F) ≃L[ℂ] ℓ²(κ, G) :=
  ContinuousLinearEquiv.ofBijective (blockMap T.toContinuousLinearMap)
    (LinearMap.ker_eq_bot.mpr (by
      intro x y he
      exact lp.ext (funext fun i => T.injective
        (congrArg (fun z : ℓ²(κ,G) => z i) he))))
    (LinearMap.range_eq_top.mpr (by
      intro y
      exact ⟨blockMap T.symm.toContinuousLinearMap y,
        lp.ext (funext fun i => T.apply_symm_apply (y i))⟩))

lemma block_single [CompleteSpace F] [CompleteSpace G] (T : F ≃L[ℂ] G) (j : κ) (x : F) :
    blockEquiv T (lp.single 2 j x) = lp.single 2 j (T x) := by
  refine lp.ext (funext fun i => ?_)
  change T ((lp.single 2 j x : ℓ²(κ,F)) i) = _
  by_cases h : i = j
  · subst i
    simp
  · simp [h]

end KiwiLean.R403.Riesz
