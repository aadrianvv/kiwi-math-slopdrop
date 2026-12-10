import KiwiLean.Nill.Wave1_1SimplexBooleanFaces
import KiwiLean.Nill.Wave1_1LocalPolynomial

open Set Polynomial
open scoped Polynomial
namespace KiwiLean.Wave1_1

variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Fintype I]

/-- All dual intervals of a full-dimensional simplex are Boolean,
including the interval at the empty face. -/
theorem simplex_toric_polynomial_one (B : AffineBasis I ℝ E)
    [Fintype (exposedFaceSet (convexHull ℝ (range B)))]
    (F : exposedFaceSet (convexHull ℝ (range B))) :
    actualDualToricPolynomial (convexHull ℝ (range B)) F = 1 := by
  classical
  let P := convexHull ℝ (range B)
  let E₀ := simplexFaceEquiv B
  let s (F : exposedFaceSet P) := E₀.symm F
  have hF (F : exposedFaceSet P) : E₀ (s F) = F := E₀.apply_symm_apply _
  have hr (F : exposedFaceSet P) : exposedFaceRank (F : Set E) = (s F).card := by
    have H := simplexFaceEquiv_rank B (s F)
    rwa [hF] at H
  have hp : exposedFaceRank P = Fintype.card I := by
    have H := simplexFaceEquiv_rank B Finset.univ
    change exposedFaceRank (simplexFace B Finset.univ) = _ at H
    simpa [simplexFace,image_univ] using H
  have hle (F G : exposedFaceSet P) : (F : Set E) ⊆ G ↔ s F ⊆ s G := by
    have H := simplexFaceEquiv_le B (s F) (s G)
    rwa [hF,hF] at H
  have hs (F G : exposedFaceSet P) : (F : Set E) ⊂ G ↔ s F ⊂ s G := by
    rw [ssubset_iff_subset_ne,Finset.ssubset_iff_subset_ne,hle]
    constructor
    · rintro ⟨H,hne⟩
      exact ⟨H,fun he => hne (congrArg Subtype.val (E₀.symm.injective he))⟩
    · rintro ⟨H,hne⟩
      exact ⟨H,fun he => hne (congrArg s (Subtype.ext he))⟩
  let R (F : exposedFaceSet P) := Finset.univ \ s F
  have hR (F : exposedFaceSet P) : (R F).card = dualFaceRank P F := by
    rw [dualFaceRank,hp,hr]
    exact (Finset.card_sdiff_of_subset (Finset.subset_univ _)).trans (by rw [Finset.card_univ])
  have hE (F : exposedFaceSet P) : ∃ e : (dualFaceBelow P F) ≃ ((R F).powerset.erase ∅),
      ∀ y, (e y).val.card = dualFaceRank P F - dualFaceRank P y.val := by
    let f (y : dualFaceBelow P F) : ((R F).powerset.erase ∅) := by
      have hy := (hs F y.val).mp (Finset.mem_filter.mp y.property).2
      refine ⟨s y.val \ s F,Finset.mem_erase.mpr ⟨?_,Finset.mem_powerset.mpr ?_⟩⟩
      · intro h
        exact (Finset.ssubset_iff_subset_ne.mp hy).2 ((le_of_lt hy).antisymm (Finset.sdiff_eq_empty_iff_subset.mp h))
      · intro i hi
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,(Finset.mem_sdiff.mp hi).2⟩
    have hin : Function.Injective f := by
      intro x y h
      apply Subtype.ext
      apply E₀.symm.injective
      have hx := le_of_lt ((hs F x.val).mp (Finset.mem_filter.mp x.property).2)
      have hy := le_of_lt ((hs F y.val).mp (Finset.mem_filter.mp y.property).2)
      have H : s x.val \ s F = s y.val \ s F := congrArg Subtype.val h
      ext i
      by_cases hi : i ∈ s F
      · exact iff_of_true (hx hi) (hy hi)
      · have E := congrArg (fun T : Finset I => i ∈ T) H
        simpa [Finset.mem_sdiff,hi] using E
    have hout : Function.Surjective f := by
      intro T
      let G : exposedFaceSet P := E₀ (s F ∪ T.val)
      have hG : s G = s F ∪ T.val := E₀.symm_apply_apply _
      have hT := Finset.mem_erase.mp T.property
      have hsub := Finset.mem_powerset.mp hT.2
      have hd : Disjoint (s F) T.val := by
        rw [Finset.disjoint_left]
        exact fun i hi hT => (Finset.mem_sdiff.mp (hsub hT)).2 hi
      have hFG : s F ⊂ s G := by
        rw [hG]
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left,?_⟩
        have hn := Finset.nonempty_iff_ne_empty.mpr hT.1
        obtain ⟨i,hi⟩ := hn
        intro h
        exact Finset.disjoint_left.mp hd (h.symm ▸ Finset.mem_union_right _ hi) hi
      refine ⟨⟨G,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hs F G).mpr hFG⟩⟩,Subtype.ext ?_⟩
      change s G \ s F = T.val
      rw [hG]
      ext i
      by_cases hi : i ∈ s F
      · simp [Finset.mem_sdiff,hi,Finset.disjoint_left.mp hd hi]
      · simp [Finset.mem_sdiff,hi]
    refine ⟨Equiv.ofBijective f ⟨hin,hout⟩,?_⟩
    intro y
    have hsub := le_of_lt ((hs F y.val).mp (Finset.mem_filter.mp y.property).2)
    have hcard := Finset.card_sdiff_of_subset hsub
    have hn := Finset.card_le_univ (s y.val)
    change (s y.val \ s F).card = _
    rw [hcard,dualFaceRank,dualFaceRank,hp,hr,hr]
    omega
  ext j
  rw [actualDualToricPolynomial_coeff,coeff_one]
  exact KiwiLean.Wave1_1Toric.boolean_toricCoeff (dualFaceRank P) (dualFaceBelow P) (dualFaceRank_drop P)
    R hR hE F j

#print axioms simplex_toric_polynomial_one
end KiwiLean.Wave1_1
