import KiwiLean.Nill.Wave1_1MaxSimplex
import KiwiLean.Nill.Wave1_1SimplexDifferences
import KiwiLean.Nill.Wave1_1ReferenceSimplex

open scoped BigOperators Matrix
namespace KiwiLean.Wave1_1

/-- An actual affine chart of the convex hull of a finite spanning vertex set
contains a fixed ball and is contained in another fixed ball, with constants
depending on dimension only. -/
theorem finite_polytope_normalized_chart
    {E I F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Fintype I] [DecidableEq I] [Fintype F]
    (b : OrthonormalBasis I ℝ E) (v : F → E)
    (hspan : ∃ s : Option I → F, Matrix.det
      (fun i j => i.elim (1 : ℝ) (fun k => b.repr (v (s j)) k) :
        Matrix (Option I) (Option I) ℝ) ≠ 0) :
    ∃ (T : E ≃ₗ[ℝ] E) (p : E),
      (∀ x, ‖x‖ ≤ (1 / ((Fintype.card I : ℝ) + 1))^2 →
        x ∈ (fun y => T y - p) '' convexHull ℝ (Set.range v)) ∧
      (∀ x ∈ (fun y => T y - p) '' convexHull ℝ (Set.range v),
        ‖x‖ ≤ 2 * (Fintype.card I : ℝ)) := by
  classical
  let w (x : F) (i : Option I) : ℝ := i.elim 1 (fun k => b.repr (v x) k)
  obtain ⟨s, a, hs, habs, hsum, hcomb⟩ :=
    KiwiLean.Wave1_1MaxSimplex.exists_bounded_barycentric w none (fun _ => rfl) hspan
  let g (i : I) := v (s (some i)) - v (s none)
  have hlin : LinearIndependent ℝ g := simplex_differences_independent b (v ∘ s) hs
  let B := basisOfLinearIndependentOfCardEqFinrank' g hlin
    (Module.finrank_eq_card_basis b.toBasis).symm
  let T := B.equiv b.toBasis (Equiv.refl I)
  have hT (i : I) : T (g i) = b i := by
    have hB : B i = g i := congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' g hlin
      (Module.finrank_eq_card_basis b.toBasis).symm) i
    rw [← hB]
    change T (B i) = b.toBasis i
    simp [T]
  let p₀ := T (v (s none))
  let f : E →ᵃ[ℝ] E := T.toLinearMap.toAffineMap - AffineMap.const ℝ E p₀
  let P := convexHull ℝ (Set.range v)
  let K := f '' P
  have hK : Convex ℝ K := (convex_convexHull ℝ _).affine_image f
  have hv (x : F) : v x ∈ P := subset_convexHull ℝ _ ⟨x, rfl⟩
  have h0 : 0 ∈ K := ⟨v (s none), hv _, by change T (v (s none)) - p₀ = 0; exact sub_self _⟩
  have hbi (i : I) : b i ∈ K := by
    refine ⟨v (s (some i)), hv _, ?_⟩
    change T (v (s (some i))) - p₀ = b i
    rw [← hT i, map_sub]
  have hV (x : F) : ∑ j, a x j • v (s j) = v x := by
    apply b.toBasis.repr.injective
    ext i
    have he := congrFun (hcomb x) (some i)
    simpa [w, map_sum, Finsupp.finsetSum_apply, Finsupp.smul_apply,
      b.coe_toBasis_repr_apply] using he
  have hDecomp (x : F) : v x - v (s none) = ∑ i, a x (some i) • g i := by
    have he := hV x
    rw [Fintype.sum_option] at he
    have hfac := hsum x
    rw [Fintype.sum_option] at hfac
    have hsum' := Finset.sum_smul (s := Finset.univ) (f := fun i => a x (some i))
      (x := v (s none))
    simp only [g, smul_sub, Finset.sum_sub_distrib, ← hsum', ← he]
    rw [show (∑ x_1, a x (some x_1)) = 1 - a x none by linarith]
    module
  have hbox_v (x : F) (i : I) : |b.repr (f (v x)) i| ≤ 1 := by
    have hf : f (v x) = ∑ j, a x (some j) • b j := by
      change T (v x) - T (v (s none)) = _
      rw [← map_sub, hDecomp, map_sum]
      simp [hT]
    have hii : b.repr (f (v x)) i = a x (some i) := by
      rw [hf, ← b.coe_toBasis_repr_apply]
      simp [map_sum, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
    rw [hii]
    exact habs _ _
  have hbox (x : E) (hx : x ∈ K) (i : I) : |b.repr x i| ≤ 1 := by
    let L : E →ᵃ[ℝ] ℝ := (b.toBasis.coord i).toAffineMap.comp f
    have H : Convex ℝ (L ⁻¹' Set.Icc (-1 : ℝ) 1) := (convex_Icc _ _).affine_preimage L
    have hsub : Set.range v ⊆ L ⁻¹' Set.Icc (-1 : ℝ) 1 := by
      rintro _ ⟨y, rfl⟩
      change b.toBasis.coord i (f (v y)) ∈ Set.Icc (-1 : ℝ) 1
      exact abs_le.mp (hbox_v y i)
    obtain ⟨y, hy, rfl⟩ := hx
    exact abs_le.mpr (convexHull_min hsub H hy)
  obtain ⟨c, hin, hout⟩ := reference_simplex_ball_bounds b K hK h0 hbi hbox
  refine ⟨T, p₀+c, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, he⟩ := hin x hx
    refine ⟨y, hy, ?_⟩
    change T y - p₀ = x+c at he
    change T y - (p₀+c) = x
    rw [← sub_sub, he]
    abel
  · rintro x ⟨y, hy, rfl⟩
    change ‖T y - (p₀+c)‖ ≤ _
    rw [← sub_sub]
    exact hout (f y) ⟨y, hy, rfl⟩

#print axioms finite_polytope_normalized_chart
end KiwiLean.Wave1_1

