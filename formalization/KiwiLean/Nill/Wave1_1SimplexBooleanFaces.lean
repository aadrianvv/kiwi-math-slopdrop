import KiwiLean.Nill.Wave1_1DualFlags
import KiwiLean.Nill.Wave1_1BooleanToric
import Mathlib.LinearAlgebra.AffineSpace.Basis

open Set
namespace KiwiLean.Wave1_1

variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Fintype I]

noncomputable def simplexFace (B : AffineBasis I ℝ E) (S : Finset I) : Set E :=
  convexHull ℝ (B '' (S : Set I))

omit [FiniteDimensional ℝ E] [Fintype I] in
theorem simplexFace_vertex_iff (B : AffineBasis I ℝ E) (S : Finset I) (i : I) :
    B i ∈ simplexFace B S ↔ i ∈ S := by
  classical
  constructor
  · intro hi
    by_contra hn
    have H := B.ind.notMem_affineSpan_sdiff i (Set.univ : Set I)
    have hS : (S : Set I) ⊆ Set.univ \ {i} := by
      intro j hj
      refine ⟨mem_univ _,?_⟩
      rintro rfl
      exact hn hj
    exact H ((convexHull_subset_affineSpan _) ((convexHull_mono (image_mono hS)) hi))
  · exact fun hi => subset_convexHull ℝ _ ⟨i,hi,rfl⟩

omit [FiniteDimensional ℝ E] [Fintype I] in
theorem simplexFace_le_iff (B : AffineBasis I ℝ E) (S T : Finset I) :
    simplexFace B S ⊆ simplexFace B T ↔ S ⊆ T := by
  exact ⟨fun h i hi => (simplexFace_vertex_iff B T i).mp (h ((simplexFace_vertex_iff B S i).mpr hi)),
    fun h => convexHull_mono (image_mono h)⟩

omit [Fintype I] in
theorem simplexFace_exposed (B : AffineBasis I ℝ E) (S : Finset I) :
    IsExposed ℝ (convexHull ℝ (range B)) (simplexFace B S) := by
  classical
  intro hn
  let T : E →ᵃ[ℝ] ℝ := ∑ i ∈ S, B.coord i
  have hsum (U : Finset I) (x : E) : (∑ i ∈ U, B.coord i) x = ∑ i ∈ U, B.coord i x := by
    induction U using Finset.induction_on with
    | empty => rfl
    | insert j U hj ih =>
      rw [Finset.sum_insert hj,Finset.sum_insert hj]
      change B.coord j x + (∑ i ∈ U, B.coord i) x = _
      rw [ih]
  have ht (i : I) : T (B i) = if i ∈ S then 1 else 0 := by
    dsimp [T]
    rw [hsum]
    simp [AffineBasis.coord_apply,eq_comm]
  have hlin (x : E) : T x = T.linear x + T 0 := by
    simpa only [vadd_eq_add,add_zero] using T.map_vadd (0:E) x
  let C := 1 - T 0
  have hle (i : I) : T.linear (B i) ≤ C := by
    have hh := hlin (B i)
    rw [ht] at hh
    unfold C
    split at hh <;> linarith
  have hcontact (i : I) : T.linear (B i) = C ↔ i ∈ S := by
    have hh := hlin (B i)
    rw [ht] at hh
    unfold C
    by_cases hi : i ∈ S
    · rw [ite_eq_left hi] at hh
      exact ⟨fun _ => hi,fun _ => by linarith⟩
    · rw [ite_eq_right hi] at hh
      exact ⟨fun h => by linarith,fun h => (hi h).elim⟩
  have hset : B '' (S : Set I) = range B ∩ {x | T.linear x = C} := by
    ext x
    exact ⟨by rintro ⟨i,hi,rfl⟩; exact ⟨⟨i,rfl⟩,(hcontact i).mpr hi⟩,
      by rintro ⟨⟨i,rfl⟩,hi⟩; exact ⟨i,(hcontact i).mp hi,rfl⟩⟩
  have hface : simplexFace B S = convexHull ℝ (range B) ∩ {x | T.linear x = C} := by
    rw [simplexFace,hset]
    exact convexHull_exposed_eq _ _ _ (by rintro _ ⟨i,rfl⟩; exact hle i)
  have hb (x : E) (hx : x ∈ convexHull ℝ (range B)) : T.linear x ≤ C :=
    convexHull_min (by rintro _ ⟨i,rfl⟩; exact hle i) (convex_halfSpace_le T.linear.isLinear C) hx
  obtain ⟨a,ha⟩ := hn
  have hA : a ∈ convexHull ℝ (range B) ∧ T.linear a = C := by rwa [hface] at ha
  refine ⟨T.linear.toContinuousLinearMap,?_⟩
  rw [hface]
  ext x
  change (x ∈ convexHull ℝ (range B) ∧ T.linear x = C) ↔
    x ∈ convexHull ℝ (range B) ∧ ∀ y ∈ convexHull ℝ (range B), T.linear y ≤ T.linear x
  exact ⟨fun ⟨hx,he⟩ => ⟨hx,fun y hy => (hb y hy).trans_eq he.symm⟩,
    fun ⟨hx,hmax⟩ => ⟨hx,(hb x hx).antisymm (hA.2 ▸ hmax a hA.1)⟩⟩

omit [FiniteDimensional ℝ E] [Fintype I] in
theorem simplexFace_rank (B : AffineBasis I ℝ E) (S : Finset I) :
    exposedFaceRank (simplexFace B S) = S.card := by
  classical
  by_cases he : S = ∅
  · simp [he,simplexFace,exposedFaceRank]
  · have hn : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr he
    let v : S → E := fun i => B i.val
    have hR : range v = B '' (S:Set I) := by
      rw [← (Subtype.range_coe : range (Subtype.val : S → I) = (S:Set I)),← range_comp]
      rfl
    let : Nonempty S := hn.to_subtype
    have hI : AffineIndependent ℝ v := B.ind.comp_embedding (Function.Embedding.subtype _)
    have hf : (simplexFace B S).Nonempty := (hR ▸ range_nonempty v).mono (subset_convexHull ℝ _)
    rw [exposedFaceRank,ite_eq_left hf,simplexFace,← direction_affineSpan,affineSpan_convexHull,
      direction_affineSpan,← hR,hI.finrank_vectorSpan_add_one,Fintype.card_coe]

noncomputable def simplexFaceEquiv (B : AffineBasis I ℝ E) :
    Finset I ≃ exposedFaceSet (convexHull ℝ (range B)) := by
  classical
  let f (S : Finset I) : exposedFaceSet (convexHull ℝ (range B)) :=
    ⟨simplexFace B S,simplexFace_exposed B S⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro S T h
    have H : simplexFace B S = simplexFace B T := congrArg Subtype.val h
    exact Finset.Subset.antisymm ((simplexFace_le_iff B S T).mp H.subset)
      ((simplexFace_le_iff B T S).mp H.symm.subset)
  · intro F
    by_cases hn : (F : Set E).Nonempty
    · obtain ⟨T,hT,htr,hf⟩ := finite_generators_exposed_face (finite_range B) F.property hn
      let S := Finset.univ.filter (fun i => B i ∈ T)
      refine ⟨S,Subtype.ext ?_⟩
      have he : B '' (S : Set I) = T := by
        ext x
        constructor
        · rintro ⟨i,hi,rfl⟩
          exact (Finset.mem_filter.mp hi).2
        · intro hx
          obtain ⟨i,rfl⟩ := htr hx
          exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩,rfl⟩
      change simplexFace B S = F.val
      rw [simplexFace,he,hf]
    · exact ⟨∅,Subtype.ext (by have hf : (F:Set E) = ∅ := Set.not_nonempty_iff_eq_empty.mp hn; simp [f,simplexFace,hf])⟩

theorem simplexFaceEquiv_rank (B : AffineBasis I ℝ E) (S : Finset I) :
    exposedFaceRank ((simplexFaceEquiv B S : exposedFaceSet (convexHull ℝ (range B))) : Set E) = S.card :=
  simplexFace_rank B S

theorem simplexFaceEquiv_le (B : AffineBasis I ℝ E) (S T : Finset I) :
    ((simplexFaceEquiv B S : exposedFaceSet (convexHull ℝ (range B))) : Set E) ⊆
        ((simplexFaceEquiv B T : exposedFaceSet (convexHull ℝ (range B))) : Set E) ↔ S ⊆ T :=
  simplexFace_le_iff B S T

#print axioms simplexFaceEquiv_rank
#print axioms simplexFace_exposed
#print axioms simplexFace_rank
end KiwiLean.Wave1_1
