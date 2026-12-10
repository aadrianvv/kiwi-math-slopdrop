import KiwiLean.Nill.Wave1_1SimplexEvalOne
import KiwiLean.Nill.Wave1_1WeakCompositions

open Set
open scoped Pointwise
namespace KiwiLean.Wave1_1

noncomputable def scaledSimplexVertex {d : ℕ} (m : ℝ) : Option (Fin d) → (Fin d → ℝ) :=
  fun p i => if p = some i then m else 0

theorem scaledSimplexVertex_zero {d : ℕ} (m : ℝ) :
    scaledSimplexVertex (d := d) m none = 0 := by ext; simp [scaledSimplexVertex]

theorem scaledSimplexVertex_sum_apply {d : ℕ} (m : ℝ) (S : Finset (Option (Fin d)))
    (w : Option (Fin d) → ℝ) (i : Fin d) :
    (∑ j ∈ S, w j • scaledSimplexVertex m j) i = if some i ∈ S then w (some i)*m else 0 := by
  classical
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,scaledSimplexVertex,mul_ite,mul_zero]
  rw [Finset.sum_ite_eq']

theorem scaledSimplex_independent {d : ℕ} {m : ℝ} (hm : m ≠ 0) :
    AffineIndependent ℝ (scaledSimplexVertex (d := d) m) := by
  classical
  rw [affineIndependent_iff]
  intro S w hs h i hi
  have hj (k : Fin d) (hk : some k ∈ S) : w (some k) = 0 := by
    have H := congrFun h k
    rw [scaledSimplexVertex_sum_apply,ite_eq_left hk] at H
    exact (mul_eq_zero.mp H).resolve_right hm
  rcases i with _|i
  · rw [← Finset.sum_erase_add _ _ hi] at hs
    have H : ∑ j ∈ S.erase none, w j = 0 := by
      apply Finset.sum_eq_zero
      intro j hJ
      obtain ⟨j,rfl⟩ := Option.ne_none_iff_exists'.mp (Finset.mem_erase.mp hJ).1
      exact hj j (Finset.mem_erase.mp hJ).2
    rwa [H,zero_add] at hs
  · exact hj i hi

theorem scaledSimplex_span {d : ℕ} {m : ℝ} (hm : m ≠ 0) :
    vectorSpan ℝ (range (scaledSimplexVertex (d := d) m)) = ⊤ := by
  classical
  rw [vectorSpan_range_eq_span_range_vsub_right _ _ none,scaledSimplexVertex_zero]
  simp only [vsub_eq_sub,sub_zero]
  apply top_unique
  rw [← (Pi.basisFun ℝ (Fin d)).span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  have H : (m⁻¹:ℝ) • scaledSimplexVertex m (some i) =
      Pi.basisFun ℝ (Fin d) i := by
    ext j
    simp only [Pi.smul_apply,smul_eq_mul,scaledSimplexVertex,Option.some.injEq,mul_ite,mul_zero,
      inv_mul_cancel₀ hm,Pi.basisFun_apply,Pi.single_apply]
    simp [eq_comm]
  rw [← H]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨some i,rfl⟩)

noncomputable def scaledSimplexBasis {d : ℕ} {m : ℝ} (hm : m ≠ 0) :
    AffineBasis (Option (Fin d)) ℝ (Fin d → ℝ) where
  toFun := scaledSimplexVertex m
  ind' := scaledSimplex_independent hm
  tot' := by
    have hn : (↑(affineSpan ℝ (range (scaledSimplexVertex (d := d) m))) : Set (Fin d → ℝ)).Nonempty :=
      (range_nonempty _).mono (subset_affineSpan _ _)
    rw [← AffineSubspace.direction_eq_top_iff_of_nonempty hn,direction_affineSpan,scaledSimplex_span hm]

#print axioms scaledSimplexBasis
end KiwiLean.Wave1_1
