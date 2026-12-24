import KiwiLean.R001.FaceLocality
import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! An upper-index criterion from a generator decomposition and disjoint
closed neighborhoods. A face away from an unchanged part of the integral
host can draw its nonintegral generators from only one site. -/
namespace KiwiLean.R001
open KiwiLean.Wave3_7 Set Finset
noncomputable section

variable {J : Type*}

private theorem exposed_hull_inter {V F : Set (J → ℝ)}
    (hF : IsExposed ℝ (convexHull ℝ V) F) (hn : F.Nonempty) :
    F = convexHull ℝ (V ∩ F) := by
  obtain ⟨L,hL⟩ := hF hn
  obtain ⟨y,hy⟩ := hn
  apply Set.Subset.antisymm
  · intro x hx
    have H := hL ▸ hx
    obtain ⟨I,_,w,z,hw,hs,hz,hxw⟩ := mem_convexHull_iff_exists_fintype.mp H.1
    have leq (i : I) := H.2 _ (subset_convexHull ℝ V (hz i))
    have sumVal : ∑ i, w i * L (z i) = L x := by
      have hh := congrArg L hxw
      simpa [map_sum,map_smul,smul_eq_mul] using hh
    have eq (i : I) (hi : w i ≠ 0) : L (z i) = L x := by
      have total : ∑ i, w i * (L x - L (z i)) = 0 := by
        simp_rw [mul_sub]
        rw [sum_sub_distrib,← sum_mul,hs,one_mul,sumVal,sub_self]
      have hterm : w i * (L x - L (z i)) ≤ 0 := by
        rw [← total]
        exact single_le_sum (fun j _ ↦ mul_nonneg (hw j) (sub_nonneg.mpr (leq j))) (mem_univ i)
      exact le_antisymm (leq i) (sub_nonpos.mp (nonpos_of_mul_nonpos_right hterm
        (lt_of_le_of_ne (hw i) (Ne.symm hi))))
    have memF (i : I) (hi : w i ≠ 0) : z i ∈ F := by
      rw [hL]
      exact ⟨subset_convexHull ℝ V (hz i),fun v hv ↦ (H.2 v hv).trans_eq (eq i hi).symm⟩
    have hn' : ∃ i, w i ≠ 0 := by
      by_contra! h
      simp [h] at hs
    obtain ⟨i₀,hi₀⟩ := hn'
    classical
    let u (i : I) := if w i = 0 then z i₀ else z i
    refine mem_convexHull_of_exists_fintype w u hw hs (fun i ↦ ?_) ?_
    · by_cases hi : w i = 0
      · simpa [u,hi] using (show z i₀ ∈ V ∩ F from ⟨hz i₀,memF i₀ hi₀⟩)
      · simpa [u,hi] using (show z i ∈ V ∩ F from ⟨hz i,memF i hi⟩)
    · rw [← hxw]
      apply sum_congr rfl
      intro i _
      by_cases hi : w i = 0 <;> simp [u,hi]
  · exact convexHull_min inter_subset_right (hF.convex (convex_convexHull ℝ V))

private theorem scale_span_lattice {F : Set (J → ℝ)} (k : ℕ) {z : J → ℤ}
    (hz : castPoint z ∈ affineSpan ℝ F) :
    castPoint (k • z) ∈ affineSpan ℝ ((fun x ↦ (k:ℝ) • x) '' F) := by
  let f : (J → ℝ) →ᵃ[ℝ] (J → ℝ) := ((k:ℝ) • LinearMap.id).toAffineMap
  have he : castPoint (k • z) = f (castPoint z) := by ext j; simp [castPoint,f]
  change castPoint (k • z) ∈ affineSpan ℝ (f '' F)
  rw [← AffineSubspace.map_span f,he]
  exact AffineSubspace.mem_map_of_mem f hz

variable [Fintype J]

/-- Only sites whose possible fractional generators span dimension at least
that of the face can impose a denominator at that dimension. -/
theorem upper_index_of_site_generators {I : Type*} [Finite I]
    {H K V : Set (J → ℝ)} (hH : IsIntegralPolytope H) (hKH : K ⊆ H)
    (hV : K = convexHull ℝ V) (N W : I → Set (J → ℝ))
    (hclosed : ∀ i, IsClosed (N i)) (hdisj : ∀ i j, i ≠ j → Disjoint (N i) (N j))
    (hkeep : ∀ x ∈ H, (∀ i, x ∉ N i) → x ∈ K) (hWN : ∀ i, W i ⊆ N i)
    (hgen : ∀ x ∈ V, (∃ z : J → ℤ, castPoint z = x) ∨ ∃ i, x ∈ W i)
    (dims den : I → ℕ)
    (hdim : ∀ i, Module.finrank ℝ (affineSpan ℝ (W i)).direction ≤ dims i)
    (hden : ∀ i x, x ∈ W i → ∃ z : J → ℤ, castPoint z = (den i:ℝ) • x)
    {F : Set (J → ℝ)} (hF : IsExposed ℝ K F) (hn : F.Nonempty)
    (k : ℕ) (hk : ∀ i, Module.finrank ℝ (affineSpan ℝ F).direction ≤ dims i → den i ∣ k) :
    ∃ z : J → ℤ, castPoint z ∈ affineSpan ℝ ((fun x ↦ (k:ℝ) • x) '' F) := by
  classical
  let O := (⋃ i, N i)ᶜ
  have hop : IsOpen O := (isClosed_iUnion_of_finite hclosed).isOpen_compl
  by_cases hout : (F ∩ O).Nonempty
  · obtain ⟨x,hx,hxO⟩ := hout
    obtain ⟨L,hFL⟩ := hF hn
    have hxF := hFL ▸ hx
    have eq : F = {y ∈ K | L y = L x} := by
      rw [hFL]
      ext y
      constructor
      · intro hy
        exact ⟨hy.1,le_antisymm (hxF.2 y hy.1) (hy.2 x hxF.1)⟩
      · rintro ⟨hy,hval⟩
        exact ⟨hy,fun z hz ↦ (hxF.2 z hz).trans_eq hval.symm⟩
    obtain ⟨z,hz⟩ := affineSpan_exposed_lattice hH hKH hop
      (fun y hy ↦ hkeep y hy.1 (fun i hi ↦ hy.2 (mem_iUnion.mpr ⟨i,hi⟩)))
      hxF.1 hxO L hxF.2
    exact ⟨k • z,scale_span_lattice k (eq.symm ▸ hz)⟩
  · have hcv : Convex ℝ K := hV ▸ convex_convexHull ℝ V
    have hall : F ⊆ ⋃ i, N i := by
      intro x hx
      by_contra hn'
      exact hout ⟨x,hx,hn'⟩
    obtain ⟨i,hi⟩ := subset_single_site N hclosed hdisj
      (hF.convex hcv).isPreconnected hn hall
    have he := exposed_hull_inter (hV ▸ hF) hn
    by_cases hz : ∃ z : J → ℤ, castPoint z ∈ V ∩ F
    · obtain ⟨z,hz⟩ := hz
      exact ⟨k • z,scale_span_lattice k (subset_affineSpan ℝ F hz.2)⟩
    · have hW : V ∩ F ⊆ W i := by
        intro x hx
        rcases hgen x hx.1 with ⟨z,rfl⟩ | ⟨j,hj⟩
        · exact False.elim (hz ⟨z,hx⟩)
        · have e : j = i := by
            by_contra hji
            exact disjoint_left.mp (hdisj j i hji) (hWN j hj) (hi hx.2)
          exact e ▸ hj
      have hfDim : Module.finrank ℝ (affineSpan ℝ F).direction ≤ dims i := by
        have hspan : affineSpan ℝ F ≤ affineSpan ℝ (W i) := by
          rw [he,affineSpan_convexHull]
          exact affineSpan_mono ℝ hW
        exact (Submodule.finrank_mono (AffineSubspace.direction_le hspan)).trans (hdim i)
      have hnonempty : (V ∩ F).Nonempty := by
        by_contra! h
        rw [h,convexHull_empty] at he
        exact hn.ne_empty he
      obtain ⟨x,hx⟩ := hnonempty
      obtain ⟨v,hv⟩ := hden i x (hW hx)
      obtain ⟨a,rfl⟩ := hk i hfDim
      refine ⟨a • v,subset_affineSpan ℝ _ ⟨x,hx.2,?_⟩⟩
      have ee : castPoint (a • v) = (a:ℝ) • castPoint v := by ext j; simp [castPoint]
      rw [ee,hv,smul_smul,Nat.cast_mul,mul_comm]

#print axioms upper_index_of_site_generators
end
end KiwiLean.R001
