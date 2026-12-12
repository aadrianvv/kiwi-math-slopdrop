import AffineEndpointCell

namespace KiwiLean.P3a
open scoped BigOperators Classical

theorem affine_max_winner_attains {ι : Type*} [LinearOrder ι]
    (S : Finset ι) (hS : S.Nonempty) (f : ι→ℤ) (i : ι)
    (hi : maxEndpointWinner S f i) :
    f i=(S.image f).max' (hS.image f) := by
  apply le_antisymm
  · exact Finset.le_max' (S.image f) _ (Finset.mem_image_of_mem f hi.1)
  · apply Finset.max'_le (S.image f) _ _
    intro x hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
    have H := hi.2 j hj
    split at H <;> omega

theorem affine_endpoint_sum_as_cells {σ ι κ : Type*} [Fintype σ] [LinearOrder ι] [LinearOrder κ]
    (I : Finset ι) (J : Finset κ) (G : Finset (IntAffine σ))
    (hI : I.Nonempty) (hJ : J.Nonempty)
    (lo : ι→IntAffine σ) (hi : κ→IntAffine σ)
    (P : Polynomial (MvPolynomial σ ℚ)) (x : σ→ℤ) :
    (∑ p∈I ×ˢ J,(affineEndpointPiece I J G lo hi P p.1 p.2).eval x) =
      let l := (I.image (fun i => (lo i).eval x)).max' (hI.image _)
      let u := -((J.image (fun i => -(hi i).eval x)).max' (hJ.image _))
      if ∀ g∈G,0≤g.eval x then
        ∑ k∈Finset.Icc l u,(P.map (MvPolynomial.eval (fun i => (x i:ℚ)))).eval (k:ℚ)
      else 0 := by
  classical
  obtain ⟨i,hiW,hu_i⟩ := affine_max_endpoint_winner_unique I hI (fun i => (lo i).eval x)
  obtain ⟨j,hjW,hu_j⟩ := affine_max_endpoint_winner_unique J hJ (fun j => -(hi j).eval x)
  have hlo := affine_max_winner_attains I hI _ i hiW
  have hhi := affine_max_winner_attains J hJ _ j hjW
  dsimp only
  rw [←hlo,←hhi,neg_neg]
  have hmem : (i,j)∈I ×ˢ J := Finset.mem_product.mpr ⟨hiW.1,hjW.1⟩
  rw [Finset.sum_eq_single_of_mem (i,j) hmem]
  · unfold AffinePolyPiece.eval
    simp only [affineEndpointPiece_guards_iff I J G lo hi P i j hiW.1 hjW.1 x]
    by_cases h : ∀ g∈G,0≤g.eval x
    · rw [ite_eq_left h]
      by_cases hh : (lo i).eval x≤(hi j).eval x
      · rw [ite_eq_left ⟨⟨hiW,hjW⟩,h,hh⟩]
        exact (ray_parametric_polynomial_summation P (lo i).toPoly (hi j).toPoly
          (fun i => (x i:ℚ)) ((lo i).eval x) ((hi j).eval x)
          ((lo i).eval_toPoly x) ((hi j).eval_toPoly x) (by omega)).symm
      · rw [ite_eq_right (fun k => hh k.2.2),Finset.Icc_eq_empty hh,Finset.sum_empty]
    · rw [ite_eq_right h,ite_eq_right (fun k => h k.2.1)]
  · rintro ⟨s,t⟩ hp hne
    obtain ⟨hs,ht⟩ := Finset.mem_product.mp hp
    unfold AffinePolyPiece.eval
    simp only [affineEndpointPiece_guards_iff I J G lo hi P s t hs ht x]
    apply ite_eq_right
    intro h
    exact hne (Prod.ext (hu_i s h.1.1) (hu_j t h.1.2))

#print axioms affine_endpoint_sum_as_cells
end KiwiLean.P3a
