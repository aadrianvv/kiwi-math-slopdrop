import KiwiLean.Nill.Wave1_1EulerSliceSum
import Mathlib.Data.Finset.Sort

open Set
namespace KiwiLean.Wave1_1

variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Fintype I]

/-- The Euler sweep assembly: if each nonempty section has Euler sum one,
then so does the polytope. The strict crossing and exceptional vertex
slices are both accounted for. -/
theorem faceEulerSum_of_section_values
    (l : I → E →ₗ[ℝ] ℝ) (b : I → ℝ)
    (hbounded : ∃ R : ℝ, ∀ y ∈ halfspacePolytope l b, ‖y‖ ≤ R)
    {S : Finset E} (hn : S.Nonempty) (hP : halfspacePolytope l b = convexHull ℝ (S:Set E))
    (f : E →ₗ[ℝ] ℝ) (hf : Set.InjOn f (S:Set E))
    (hSlice : ∀ c : ℝ, (halfspacePolytope l b ∩ {x | f x = c}).Nonempty →
      faceEulerSum (halfspacePolytope l b ∩ {x | f x = c}) = 1) :
    faceEulerSum (halfspacePolytope l b) = 1 := by
  classical
  let P := halfspacePolytope l b
  change P = convexHull ℝ (S : Set E) at hP
  let M := S.image f
  have hMn : M.Nonempty := hn.image _
  let m := M.card - 1
  have hm : M.card = m+1 := by have := hMn.card_pos; dsimp [m]; omega
  let σ := M.orderIsoOfFin hm
  let τ (i : Fin (m+1)) : ℝ := (σ i).val
  have hτ : StrictMono τ := fun _ _ hi => σ.strictMono hi
  have hHeight (i : Fin (m+1)) : ∃ x ∈ P, f x = τ i := by
    obtain ⟨x,hx,he⟩ := Finset.mem_image.mp (σ i).property
    exact ⟨x,hP ▸ subset_convexHull ℝ _ hx,he⟩
  have hpF : (nonemptyExposedFaces P).Finite := hP ▸ nonemptyExposedFaces_finite S.finite_toSet
  let F := nonemptyExposedFaces P
  let : Fintype F := hpF.fintype
  have hv (G : F) : ∃ u ∈ S, ∃ v ∈ S, u ∈ G.val ∧ v ∈ G.val ∧
      (∀ x ∈ G.val, f u ≤ f x ∧ f x ≤ f v) ∧
      (f u = f v ↔ Module.finrank ℝ (vectorSpan ℝ G.val)=0) :=
    generic_height_face_extrema S.finite_toSet (hP ▸ G.property.1) G.property.2 f hf
  choose u hu v hv huG hvG hbounds hcollapse using hv
  let lo₀ (G : F) := σ.symm ⟨f (u G),Finset.mem_image.mpr ⟨u G,hu G,rfl⟩⟩
  let hi₀ (G : F) := σ.symm ⟨f (v G),Finset.mem_image.mpr ⟨v G,hv G,rfl⟩⟩
  let lo (G : F) : ℕ := (lo₀ G).val
  let hi (G : F) : ℕ := (hi₀ G).val
  let dim (G : F) := Module.finrank ℝ (vectorSpan ℝ G.val)
  have hlu (G : F) : τ (lo₀ G) = f (u G) := by simp [τ,lo₀]
  have hhv (G : F) : τ (hi₀ G) = f (v G) := by simp [τ,hi₀]
  have hL (G : F) : lo G ≤ hi G := by
    change lo₀ G ≤ hi₀ G
    apply hτ.le_iff_le.mp
    rw [hlu,hhv]
    exact (hbounds G _ (hvG G)).1
  have hU (G : F) : hi G ≤ m := Nat.le_of_lt_succ (hi₀ G).isLt
  have hD (G : F) (H : dim G ≠ 0) : lo G < hi G := by
    change lo₀ G < hi₀ G
    apply hτ.lt_iff_lt.mp
    rw [hlu,hhv]
    exact lt_of_le_of_ne ((hbounds G _ (hvG G)).1) (fun he => H ((hcollapse G).mp he))
  have htrans (G : Set E) (hG : G ∈ nonemptyExposedFaces P)
      (hd : Module.finrank ℝ (vectorSpan ℝ G) ≠ 0) : ∃ y ∈ vectorSpan ℝ G, f y ≠ 0 :=
    nonconstant_on_positive_dim_face S.finite_toSet (hP ▸ hG.1) hG.2 f hf hd
  have hcross (G : F) (c : ℝ) (hd : dim G ≠ 0) :
      G.val ∈ sectionCrossingFaces l b f c ↔ f (u G) < c ∧ c < f (v G) := by
    rw [crossing_face_iff_strict_between l b hbounded f c G.property.1 G.property.2
      (htrans _ G.property hd)]
    exact ⟨fun ⟨x,hx,y,hy,h₁,h₂⟩ => ⟨((hbounds G _ hx).1).trans_lt h₁,
      h₂.trans_le ((hbounds G _ hy).2)⟩,fun h => ⟨u G,huG G,v G,hvG G,h⟩⟩
  let W (c : ℝ) (G : F) : ℤ := if G.val ∈ sectionCrossingFaces l b f c
    then sweepWeight (dim G - 1) else 0
  have hsum (c : ℝ) : faceEulerSum (P ∩ {x | f x = c}) = ∑ G : F, W c G := by
    rw [faceEulerSum_section_eq_crossing l b hbounded hpF f c htrans]
    exact sum_over_finite_set hpF _
  have hmark (k : ℕ) (hk : k ≤ m) : ∑ G : F, atMarker (dim G) (lo G) (hi G) k = 1 := by
    let K : Fin (m+1) := ⟨k,Nat.lt_succ_of_le hk⟩
    obtain ⟨x,hx,he⟩ := hHeight K
    have h1 := hSlice (τ K) ⟨x,hx,he⟩
    rw [hsum] at h1
    rw [← h1]
    apply Finset.sum_congr rfl
    intro G _
    by_cases hzero : dim G = 0
    · simp only [atMarker, hzero,ite_eq_left, W]
      rw [zero_dim_face_crossing_iff l b hbounded f _ (huG G) G.property.1 hzero,← hlu]
      have H : τ (lo₀ G) = τ K ↔ k = lo G := ⟨fun h => (congrArg Fin.val (hτ.injective h)).symm,
        fun h => congrArg τ (Fin.ext h.symm)⟩
      rw [H]
      simp [sweepWeight]
    · simp only [atMarker, W,ite_eq_right hzero]
      rw [hcross G _ hzero, ← hlu, ← hhv, hτ.lt_iff_lt,hτ.lt_iff_lt]
      by_cases p : lo G < k ∧ k < hi G
      · have q : lo₀ G < K ∧ K < hi₀ G := p
        rw [ite_eq_left p,ite_eq_left q]
      · have q : ¬(lo₀ G < K ∧ K < hi₀ G) := p
        rw [ite_eq_right p,ite_eq_right q]
  have hgap (k : ℕ) (hk : k < m) : ∑ G : F, atGap (dim G) (lo G) (hi G) k = 1 := by
    let K : Fin (m+1) := ⟨k,by omega⟩
    let K' : Fin (m+1) := ⟨k+1,by omega⟩
    let c := (τ K + τ K')/2
    have hKK' : τ K < τ K' := hτ (by change k < k+1; omega)
    have hkc : τ K < c := by dsimp [c]; linarith
    have hck : c < τ K' := by dsimp [c]; linarith
    have hgapL (j : Fin (m+1)) : τ j < c ↔ j.val ≤ k := by
      refine ⟨fun H => ?_,fun J => (hτ.monotone (show j ≤ K from J)).trans_lt hkc⟩
      by_contra! H'
      exact not_lt_of_ge (hck.le.trans (hτ.monotone (show K' ≤ j from H'))) H
    have hgapR (j : Fin (m+1)) : c < τ j ↔ k < j.val := by
      refine ⟨fun H => ?_,fun J => hck.trans_le (hτ.monotone (show K' ≤ j from J))⟩
      by_contra! H'
      exact not_lt_of_ge ((hτ.monotone (show j ≤ K from H')).trans hkc.le) H
    obtain ⟨x,hx,he⟩ := hHeight K
    obtain ⟨y,hy,hye⟩ := hHeight K'
    let w := (1/2:ℝ) • x + (1/2:ℝ) • y
    have hpconv : Convex ℝ P := hP ▸ convex_convexHull ℝ (↑S : Set E)
    have hw : w ∈ P := hpconv hx hy (by norm_num) (by norm_num) (by norm_num)
    have hwe : f w = c := by simp [w,c,he,hye]; ring
    have h1 := hSlice c ⟨w,hw,hwe⟩
    rw [hsum] at h1
    rw [← h1]
    apply Finset.sum_congr rfl
    intro G _
    by_cases hzero : dim G = 0
    · simp only [atGap, hzero,ite_eq_left,W]
      rw [zero_dim_face_crossing_iff l b hbounded f _ (huG G) G.property.1 hzero, ← hlu]
      have H : τ (lo₀ G) ≠ c := by
        intro h
        by_cases hl : lo G ≤ k
        · exact ((hgapL _).mpr hl).ne h
        · exact ((hgapR _).mpr (lt_of_not_ge hl)).ne' h
      simp [H]
    · simp only [atGap, W,ite_eq_right hzero]
      rw [hcross G _ hzero,← hlu,← hhv,hgapL,hgapR]
      by_cases p : lo G ≤ k ∧ k < hi G
      · have q : (lo₀ G).val ≤ k ∧ k < (hi₀ G).val := p
        rw [ite_eq_left p,ite_eq_left q]
      · have q : ¬((lo₀ G).val ≤ k ∧ k < (hi₀ G).val) := p
        rw [ite_eq_right p,ite_eq_right q]
  have he := sweep_euler_integrates (Finset.univ : Finset F) m dim lo hi
    (fun G _ => hL G) (fun G _ => hU G) (fun G _ => hD G) hmark hgap
  rw [faceEulerSum,finsum_eq_sum_of_fintype]
  exact he

#print axioms faceEulerSum_of_section_values
end KiwiLean.Wave1_1
