import KiwiLean.Nill.Wave1_1FaceGrading

open Set
namespace KiwiLean.Wave1_1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A farthest vertex in auxiliary Euclidean coordinates is uniquely exposed
by its dot product, without assuming the original norm is Euclidean. -/
theorem exists_exposed_vertex_of_finite_hull {I : Type*} [Fintype I] [Nonempty I] (v : I → E) :
    ∃ a : E, a ∈ range v ∧ IsExposed ℝ (convexHull ℝ (range v)) {a} := by
  classical
  let b := Module.finBasis ℝ E
  let Q (x : E) := ∑ j, (b.repr x j)^2
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (Q ∘ v) Finset.univ_nonempty
  let a := v i
  let L : E →ₗ[ℝ] ℝ := ∑ j, (b.repr a j) • b.coord j
  have hL (x : E) : L x = ∑ j, b.repr a j * b.repr x j := by simp [L,LinearMap.sum_apply,Module.Basis.coord_apply]
  have ha : L a = Q a := by rw [hL]; simp only [Q,pow_two]
  have hdist (x : E) : ∑ j, (b.repr x j - b.repr a j)^2 = Q x - 2 * L x + Q a := by
    calc
      _ = ∑ j, ((b.repr x j)^2 - 2 * (b.repr a j * b.repr x j) + (b.repr a j)^2) := by
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← hL]
  have H (k : I) : 2 * L (v k) ≤ Q a + Q (v k) := by
    have HH : 0 ≤ ∑ j, (b.repr (v k) j - b.repr a j)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [hdist] at HH
    linarith
  have hmax (k : I) : L (v k) ≤ Q a := by
    have Hq : Q (v k) ≤ Q a := hi k (Finset.mem_univ k)
    linarith [H k]
  have heq (k : I) (hk : L (v k) = Q a) : v k = a := by
    have Hq : Q (v k) ≤ Q a := hi k (Finset.mem_univ k)
    have hsum : ∑ j, (b.repr (v k) j - b.repr a j)^2 = 0 := by
      rw [hdist]
      linarith [H k]
    apply b.repr.injective
    ext j
    have Hz := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => sq_nonneg (b.repr (v k) l - b.repr a l))).mp hsum j (Finset.mem_univ _)
    exact sub_eq_zero.mp ((pow_eq_zero_iff (by norm_num)).mp Hz)
  have hset : range v ∩ {x | L x = Q a} = {a} := by
    ext x
    constructor
    · rintro ⟨⟨k,rfl⟩,hk⟩
      exact heq k hk
    · intro hx
      rw [Set.mem_singleton_iff] at hx
      subst x
      exact ⟨⟨i,rfl⟩,ha⟩
  have hHull : convexHull ℝ (range v) ∩ {x | L x = Q a} = {a} := by
    rw [← convexHull_exposed_eq (range v) L (Q a) (by rintro _ ⟨k,rfl⟩; exact hmax k),
      hset,convexHull_singleton]
  refine ⟨a,⟨i,rfl⟩,fun _ => ⟨L.toContinuousLinearMap,?_⟩⟩
  rw [← hHull]
  ext x
  change (x ∈ convexHull ℝ (range v) ∧ L x = Q a) ↔
    x ∈ convexHull ℝ (range v) ∧ ∀ y ∈ convexHull ℝ (range v), L y ≤ L x
  have hb : ∀ x ∈ convexHull ℝ (range v), L x ≤ Q a :=
    convexHull_min (by rintro _ ⟨k,rfl⟩; exact hmax k) (convex_halfSpace_le L.isLinear _)
  exact ⟨fun ⟨hx,h⟩ => ⟨hx,fun y hy => (hb y hy).trans_eq h.symm⟩,
    fun ⟨hx,h⟩ => ⟨hx,(hb x hx).antisymm (ha ▸ h a (subset_convexHull ℝ _ ⟨i,rfl⟩))⟩⟩

/-- A nonempty exposed face of a finite convex hull contains a singleton
that is exposed in the original hull as well. -/
theorem exists_exposed_singleton_in_face {I : Type*} [Fintype I] (v : I → E)
    {F : Set E} (hF : IsExposed ℝ (convexHull ℝ (range v)) F) (hn : F.Nonempty) :
    ∃ x ∈ F, IsExposed ℝ (convexHull ℝ (range v)) {x} := by
  classical
  obtain ⟨f,c,hf,he⟩ := exposed_normal_form hF hn
  let J := {i : I // f (v i) = c}
  let w : J → E := fun i => v i
  have hr : range w = range v ∩ {x | f x = c} := by
    ext x
    exact ⟨by rintro ⟨⟨i,hi⟩,rfl⟩; exact ⟨⟨i,rfl⟩,hi⟩,
      by rintro ⟨⟨i,rfl⟩,hi⟩; exact ⟨⟨i,hi⟩,rfl⟩⟩
  have hH : convexHull ℝ (range w) = F := by
    rw [hr,he]
    exact convexHull_exposed_eq (range v) f.toLinearMap c
      (by rintro _ ⟨i,rfl⟩; exact hf _ (subset_convexHull ℝ _ ⟨i,rfl⟩))
  obtain ⟨i⟩ : Nonempty J := by
    by_contra! h
    have : IsEmpty J := h
    rw [← hH, range_eq_empty w, convexHull_empty] at hn
    exact not_nonempty_empty hn
  have : Nonempty J := ⟨i⟩
  obtain ⟨x,hx,hh⟩ := exists_exposed_vertex_of_finite_hull w
  rw [hH] at hh
  exact ⟨x,hH ▸ subset_convexHull ℝ _ hx,exposed_transitive_polytope v hF hh⟩

/-- Grading of exposed faces, including the empty face. -/
noncomputable def exposedFaceRank (F : Set E) : ℕ :=
  open Classical in if F.Nonempty then Module.finrank ℝ (vectorSpan ℝ F) + 1 else 0

omit [FiniteDimensional ℝ E] in
theorem exposedFaceRank_empty : exposedFaceRank (∅ : Set E) = 0 := by
  simp [exposedFaceRank]

theorem exposed_full_cover_rank {I : Type*} [Fintype I] (v : I → E)
    {F G : Set E}
    (hF : IsExposed ℝ (convexHull ℝ (range v)) F)
    (hG : IsExposed ℝ (convexHull ℝ (range v)) G)
    (hFG : F ⊂ G)
    (hcover : ¬ ∃ H : Set E, IsExposed ℝ (convexHull ℝ (range v)) H ∧ F ⊂ H ∧ H ⊂ G) :
    exposedFaceRank F + 1 = exposedFaceRank G := by
  classical
  obtain hE | hn := F.eq_empty_or_nonempty
  · subst F
    have hgn : G.Nonempty := by
      exact ⟨_,(Set.ssubset_iff_exists.mp hFG).2.choose_spec.1⟩
    obtain ⟨x,hx,hxE⟩ := exists_exposed_singleton_in_face v hG hgn
    have hsub : {x} ⊆ G := singleton_subset_iff.mpr hx
    have hg : G = {x} := by
      by_contra hh
      exact hcover ⟨{x},hxE,
        Set.ssubset_iff_exists.mpr ⟨empty_subset _,x,mem_singleton x,notMem_empty x⟩,
        Set.ssubset_iff_subset_ne.mpr ⟨hsub,Ne.symm hh⟩⟩
    rw [hg,exposedFaceRank_empty]
    simp [exposedFaceRank]
  · have hgn := hn.mono (Set.ssubset_iff_subset_ne.mp hFG).1
    have H := exposed_face_cover_dim v hF hG hn hFG hcover
    simp only [exposedFaceRank,ite_eq_left hn,ite_eq_left hgn]
    exact congrArg (· + 1) H

#print axioms exists_exposed_singleton_in_face
#print axioms exposed_full_cover_rank
#print axioms exists_exposed_vertex_of_finite_hull
end KiwiLean.Wave1_1
