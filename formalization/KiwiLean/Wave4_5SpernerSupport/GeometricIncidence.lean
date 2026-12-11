import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Tactic
import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-! Geometric top-cell coverage, one cell per facet side, and affine boundary traces. -/

namespace KiwiLean.Wave4_5
open Set Filter
open scoped Topology

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- At a point in the relative interior of a facet, the missing barycentric
coordinate is the sole local constraint on the corresponding simplex. -/
theorem simplex_locally_halfspace (b : AffineBasis ι ℝ E) (j : ι) (x : E)
    (h : ∀ i, i ≠ j → 0 < b.coord i x) :
    ∀ᶠ y in 𝓝 x, (y ∈ convexHull ℝ (range b) ↔ 0 ≤ b.coord j y) ∧
                  (y ∈ interior (convexHull ℝ (range b)) ↔ 0 < b.coord j y) := by
  classical
  have hpos : ∀ᶠ y in 𝓝 x, ∀ i, i ≠ j → 0 < b.coord i y := by
    rw [Filter.eventually_all]
    intro i
    by_cases hc : i = j
    · exact Filter.Eventually.of_forall (by simp [hc])
    · have he : ∀ᶠ y in 𝓝 x, 0 < b.coord i y :=
        (continuous_barycentric_coord b i).continuousAt.eventually (lt_mem_nhds (h i hc))
      exact he.mono (fun _ hy _ => hy)
  filter_upwards [hpos] with y hy
  rw [b.interior_convexHull,
    b.convexHull_eq_nonneg_coord]
  constructor
  · constructor
    · intro hy'; exact hy' j
    · intro hj i
      by_cases hh : i=j
      · simpa [hh] using hj
      · exact le_of_lt (hy i hh)
  · constructor
    · intro hy'; exact hy' j
    · intro hj i
      by_cases hh : i=j
      · simpa [hh] using hj
      · exact hy i hh

/-- A finite family of closed cells can be discarded near any point it misses.
This turns coverage by a finite triangulation into coverage by incident cells. -/
theorem eventually_only_incident_closed_cells {α T : Type*} [TopologicalSpace α]
    {x : α} [Fintype T] (K : T → Set α) (hK : ∀ t, IsClosed (K t)) :
    ∀ᶠ y in 𝓝 x, ∀ t, y ∈ K t → x ∈ K t := by
  classical
  rw [Filter.eventually_all]
  intro t
  by_cases hx : x ∈ K t
  · exact Filter.Eventually.of_forall (fun _ _ => hx)
  · have hh := (hK t).isOpen_compl.mem_nhds (show x ∈ (K t)ᶜ from hx)
    exact Filter.Eventually.mono hh (fun y hy hy' => (hy hy').elim)

/-- If two full cells containing a facet-interior point have a common
inward direction, their interiors overlap. This rules out two cells on
the same side of a facet in a geometric simplicial complex. -/
theorem shared_inward_direction_meets_interiors {κ : Type*} [Fintype κ]
    (b : AffineBasis ι ℝ E) (c : AffineBasis κ ℝ E) (j : ι) (k : κ) (x z : E)
    (bj : b.coord j x = 0) (ck : c.coord k x = 0)
    (hb : ∀ i, i ≠ j → 0 < b.coord i x) (hc : ∀ i, i ≠ k → 0 < c.coord i x)
    (bz : 0 < b.coord j z) (cz : 0 < c.coord k z) :
    (interior (convexHull ℝ (range b)) ∩ interior (convexHull ℝ (range c))).Nonempty := by
  let f : ℝ →ᵃ[ℝ] E := AffineMap.lineMap x z
  have hf : Continuous (f : ℝ → E) := f.continuous_of_finiteDimensional
  have hlim : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 x) := by
    have hh := hf.continuousAt (x := (0:ℝ))
    rw [ContinuousAt, show f 0 = x from AffineMap.lineMap_apply_zero _ _] at hh
    exact hh.mono_left nhdsWithin_le_nhds
  have hgt : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hB := hlim.eventually (simplex_locally_halfspace b j x hb)
  have hC := hlim.eventually (simplex_locally_halfspace c k x hc)
  obtain ⟨t, hti, hTb, hTc⟩ := (hgt.and (hB.and hC)).exists
  refine ⟨f t, hTb.2.mpr ?_, hTc.2.mpr ?_⟩
  · have hh := congrArg (fun g : ℝ →ᵃ[ℝ] ℝ => g t) ((b.coord j).comp_lineMap x z)
    change b.coord j (f t) = AffineMap.lineMap (b.coord j x) (b.coord j z) t at hh
    rw [hh, AffineMap.lineMap_apply_ring, bj, mul_zero, zero_add]
    exact mul_pos hti bz
  · have hh := congrArg (fun g : ℝ →ᵃ[ℝ] ℝ => g t) ((c.coord k).comp_lineMap x z)
    change c.coord k (f t) = AffineMap.lineMap (c.coord k x) (c.coord k z) t at hh
    rw [hh, AffineMap.lineMap_apply_ring, ck, mul_zero, zero_add]
    exact mul_pos hti cz

omit [FiniteDimensional ℝ E] in
/-- A ray into a finite closed cover enters a member of the cover that
already contains the ray origin. -/
theorem ray_meets_incident_cell {T : Type*} [Fintype T] (K : T → Set E)
    (hK : ∀ t, IsClosed (K t)) {C : Set E} (hC : Convex ℝ C)
    (hcover : ∀ y ∈ C, ∃ t, y ∈ K t) {x z : E} (hx : x ∈ C) (hz : z ∈ C) :
    ∃ t : T, x ∈ K t ∧ ∃ q ∈ Ioo (0:ℝ) 1, AffineMap.lineMap x z q ∈ K t := by
  let f : ℝ →ᵃ[ℝ] E := AffineMap.lineMap x z
  have hf : Continuous (f : ℝ → E) := by
    change Continuous (fun t : ℝ => AffineMap.lineMap x z t)
    simp only [AffineMap.lineMap_apply_module']
    fun_prop
  have hlim : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 x) := by
    have hh := hf.continuousAt (x := (0:ℝ))
    rw [ContinuousAt, show f 0 = x from AffineMap.lineMap_apply_zero _ _] at hh
    exact hh.mono_left nhdsWithin_le_nhds
  have hgt : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hlt : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 :=
    (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds
  obtain ⟨q,hq0,hq1,hnear⟩ :=
    (hgt.and (hlt.and (hlim.eventually (eventually_only_incident_closed_cells K hK)))).exists
  obtain ⟨t,ht⟩ := hcover _ (hC.lineMap_mem hx hz ⟨hq0.le,hq1.le⟩)
  exact ⟨t,hnear t ht,q,⟨hq0,hq1⟩,ht⟩

end KiwiLean.Wave4_5

namespace KiwiLean.Wave4_5
open Set Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An affine equation valid at each vertex holds everywhere in their hull. -/
theorem affine_zero_on_hull (f : E →ᵃ[ℝ] ℝ) {s : Set E}
    (h : ∀ v ∈ s, f v = 0) {x : E} (hx : x ∈ convexHull ℝ s) : f x = 0 := by
  let g : E →ᵃ[ℝ] ℝ := AffineMap.const ℝ E 0
  exact AffineMap.eqOn_affineSpan (g := g) h (convexHull_subset_affineSpan s hx)

/-- Any positive coordinate of a point in the hull of a subset of an
affine basis must have its vertex in the subset. -/
theorem coord_ne_zero_imp_mem_face {ι : Type*} (b : AffineBasis ι ℝ E)
    {s : Set E} (hs : s ⊆ range b) {i : ι} {x : E} (hx : x ∈ convexHull ℝ s)
    (hi : b.coord i x ≠ 0) : b i ∈ s := by
  by_contra hb
  apply hi
  apply affine_zero_on_hull (b.coord i) _ hx
  intro v hv
  obtain ⟨j,rfl⟩ := hs hv
  exact b.coord_apply_ne (by rintro rfl; exact hb hv)

/-- A positive-support point of the facet can only meet cells that
contain the whole facet, by the face-to-face intersection axiom. -/
theorem support_face_of_incident_cell {ι : Type*} (K : Geometry.SimplicialComplex ℝ E)
    (b : AffineBasis ι ℝ E) {s t : Finset E} (hs : s ∈ K.faces) (ht : t ∈ K.faces)
    (hb : (s : Set E) ⊆ range b)
    {x : E} (hxs : x ∈ convexHull ℝ (s : Set E)) (hxt : x ∈ convexHull ℝ (t : Set E))
    (hpos : ∀ j, b j ∈ s → b.coord j x ≠ 0) :
    s ⊆ t := by
  classical
  have hx : x ∈ convexHull ℝ (↑(s ∩ t) : Set E) := by simpa only [Finset.coe_inter] using K.inter_subset_convexHull hs ht ⟨hxs,hxt⟩
  intro v hv
  obtain ⟨j,rfl⟩ := hb hv
  have hh := coord_ne_zero_imp_mem_face b
    (s := (↑(s ∩ t) : Set E)) (fun _ hw => hb (Finset.mem_inter.mp hw).1) hx (hpos j hv)
  exact (Finset.mem_inter.mp hh).2

/-- Distinct full-size cells in a face-to-face triangulation have disjoint
interiors. Equal size here is just their common vertex count. -/
theorem distinct_cells_disjoint_interiors {ι : Type*} [Finite ι]
    (K : Geometry.SimplicialComplex ℝ E) (b : AffineBasis ι ℝ E)
    {s t : Finset E} (hs : s ∈ K.faces) (ht : t ∈ K.faces)
    (hb : (s : Set E) = range b) (hcard : s.card = t.card) (hne : s ≠ t) :
    Disjoint (interior (convexHull ℝ (s : Set E))) (interior (convexHull ℝ (t : Set E))) := by
  rw [Set.disjoint_left]
  intro x hxs hxt
  apply hne
  apply Finset.eq_of_subset_of_card_le _ hcard.ge
  refine support_face_of_incident_cell K b hs ht hb.subset (interior_subset hxs)
    (interior_subset hxt) ?_
  rw [hb,b.interior_convexHull] at hxs
  exact fun j _ => (hxs j).ne'

/-- The barycentric apex coordinate determines any affine height vanishing
on the other vertices, including its sign. -/
theorem affine_height_eq_apex_coord {ι : Type*} (b : AffineBasis ι ℝ E)
    (j : ι) (f : E →ᵃ[ℝ] ℝ) (h : ∀ i, i ≠ j → f (b i) = 0) :
    f = (f (b j)) • b.coord j := by
  classical
  apply AffineMap.ext_on b.tot
  rintro _ ⟨i,rfl⟩
  by_cases hh : i=j
  · subst i
    simp [b.coord_apply_eq]
  · simp [h i hh, b.coord_apply_ne (Ne.symm hh)]

end KiwiLean.Wave4_5

namespace KiwiLean.Wave4_5
open Set Filter
open scoped Topology

variable {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype T]

/-- In a finite closed cover of a convex body, the members with nonempty
interior alone cover. This also applies inside a facet's affine span. -/
theorem full_cells_cover (K : T → Set E) (hk : ∀ t, IsClosed (K t))
    {C : Set E} (hc : Convex ℝ C) (hci : (interior C).Nonempty)
    (hcover : ∀ x ∈ C, ∃ t, x ∈ K t) :
    ∀ x ∈ C, ∃ t, (interior (K t)).Nonempty ∧ x ∈ K t := by
  classical
  let S := {t : T // (interior (K t)).Nonempty}
  let U := ⋃ t : S, K t.1
  let D := {t : T // interior (K t) = ∅}
  let V := ⋂ t : D, (K t.1)ᶜ
  have hU : IsClosed U := isClosed_iUnion_of_finite (fun i : S => hk i.1)
  have hV : Dense V := dense_iInter_of_isOpen
    (fun t : D => (hk t.1).isOpen_compl)
    (fun t : D => interior_eq_empty_iff_dense_compl.mp t.2)
  have hVU : V ∩ interior C ⊆ U := by
    rintro x ⟨hv,hx⟩
    obtain ⟨t,ht⟩ := hcover x (interior_subset hx)
    by_cases h : (interior (K t)).Nonempty
    · exact mem_iUnion.mpr ⟨⟨t,h⟩,ht⟩
    · exact ((mem_iInter.mp hv ⟨t,Set.not_nonempty_iff_eq_empty.mp h⟩) ht).elim
  have hsub : interior C ⊆ U :=
    (hV.open_subset_closure_inter isOpen_interior).trans (closure_minimal (by rw [Set.inter_comm]; exact hVU) hU)
  have hCsub : C ⊆ U := by
    have hh := closure_minimal hsub hU
    rw [hc.closure_interior_eq_closure_of_nonempty_interior hci] at hh
    exact subset_closure.trans hh
  intro x hx
  obtain ⟨t,ht⟩ := mem_iUnion.mp (hCsub hx)
  exact ⟨t.1,t.2,ht⟩

/-- The maximal-dimensional hulls of a finite geometric triangulation
cover its underlying convex body. No purity axiom is needed. -/
theorem geometric_top_cell_cover (K : Geometry.SimplicialComplex ℝ E)
    (hfin : K.faces.Finite) (hc : Convex ℝ K.space) (hci : (interior K.space).Nonempty)
    {x : E} (hx : x ∈ K.space) :
    ∃ t ∈ K.faces, t.card = Module.finrank ℝ E + 1 ∧ x ∈ convexHull ℝ (t : Set E) := by
  let : Fintype K.faces := hfin.fintype
  let hull (t : K.faces) : Set E := convexHull ℝ ((t.val : Finset E) : Set E)
  have hc' : ∀ y ∈ K.space, ∃ t : K.faces, y ∈ hull t := by
    intro y hy
    obtain ⟨t,ht,hy⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hy
    exact ⟨⟨t,ht⟩,hy⟩
  obtain ⟨⟨t,ht⟩,hnt,hxt⟩ :=
    full_cells_cover hull (fun t => (Set.Finite.isCompact_convexHull ℝ t.val.finite_toSet).isClosed)
      hc hci hc' x hx
  have ha := affineSpan_eq_top_of_nonempty_interior hnt
  have hb : (Set.range ((↑) : t → E)) = (t : Set E) := by ext a; simp
  have hi := K.indep ht
  have hcard := (AffineIndependent.affineSpan_eq_top_iff_card_eq_finrank_add_one hi).mp (by simpa only [hb] using ha)
  exact ⟨t,ht,by simpa using hcard,hxt⟩

end KiwiLean.Wave4_5

namespace KiwiLean.Wave4_5
open Set Filter
open scoped Topology

variable {E T I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype T] [Fintype I]

/-- At each available side of a facet, exactly one incident top cell is
inward. The lemma uses a finite face-to-face cover and a single affine
side functional shared by the cells. -/
theorem unique_incident_cell_on_positive_side
    (b : T → AffineBasis I ℝ E) (apex : T → I) (f : E →ᵃ[ℝ] ℝ)
    {C : Set E} (hC : Convex ℝ C)
    (hcover : ∀ y ∈ C, ∃ t, y ∈ convexHull ℝ (range (b t)))
    (hdisj : ∀ {s t : T}, s ≠ t →
      Disjoint (interior (convexHull ℝ (range (b s))))
        (interior (convexHull ℝ (range (b t)))))
    {x z : E} (hx : x ∈ C) (hz : z ∈ C) (hfx : f x = 0) (hfz : 0 < f z)
    (hfacet : ∀ t, x ∈ convexHull ℝ (range (b t)) →
      (b t).coord (apex t) x = 0 ∧
        (∀ i, i ≠ apex t → 0 < (b t).coord i x) ∧
        (∀ i, i ≠ apex t → f (b t i) = 0) ∧ f (b t (apex t)) ≠ 0) :
    ∃! t, x ∈ convexHull ℝ (range (b t)) ∧ 0 < f (b t (apex t)) := by
  let K (t : T) : Set E := convexHull ℝ (range (b t))
  have hk (t : T) : IsClosed (K t) := (Set.Finite.isCompact_convexHull ℝ (Set.finite_range (b t))).isClosed
  have prop_positive (t : T) (ht : x ∈ K t) (ha : 0 < f (b t (apex t))) :
      0 < (b t).coord (apex t) z := by
    have H := congrArg (fun g : E →ᵃ[ℝ] ℝ => g z)
      (affine_height_eq_apex_coord (b t) (apex t) f (hfacet t ht).2.2.1)
    change f z = f (b t (apex t)) * (b t).coord (apex t) z at H
    exact pos_of_mul_pos_right (H ▸ hfz) ha.le
  obtain ⟨t, ht, q, hq, hy⟩ := ray_meets_incident_cell K hk hC hcover hx hz
  have hposq : 0 < f (AffineMap.lineMap x z q) := by
    have hh := congrArg (fun g : ℝ →ᵃ[ℝ] ℝ => g q) (f.comp_lineMap x z)
    change f (AffineMap.lineMap x z q) = AffineMap.lineMap (f x) (f z) q at hh
    rw [hh, AffineMap.lineMap_apply_ring, hfx, mul_zero, zero_add]
    exact mul_pos hq.1 hfz
  have hat : 0 < f (b t (apex t)) := by
    have H := congrArg (fun g : E →ᵃ[ℝ] ℝ => g (AffineMap.lineMap x z q))
      (affine_height_eq_apex_coord (b t) (apex t) f (hfacet t ht).2.2.1)
    change f (AffineMap.lineMap x z q) =
      f (b t (apex t)) * (b t).coord (apex t) (AffineMap.lineMap x z q) at H
    have hy' : AffineMap.lineMap x z q ∈ convexHull ℝ (range (b t)) := hy
    rw [(b t).convexHull_eq_nonneg_coord] at hy'
    exact pos_of_mul_pos_left (H ▸ hposq) (hy' _)
  refine ⟨t, ⟨ht,hat⟩, ?_⟩
  rintro s ⟨hs,has⟩
  by_contra hn
  have hm := shared_inward_direction_meets_interiors (b s) (b t) (apex s) (apex t) x z
    (hfacet s hs).1 (hfacet t ht).1 (hfacet s hs).2.1 (hfacet t ht).2.1
    (prop_positive s hs has) (prop_positive t ht hat)
  exact (Set.not_disjoint_iff_nonempty_inter.mpr hm) (hdisj hn)

end KiwiLean.Wave4_5

namespace KiwiLean.Wave4_5
open Set Filter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- At a supporting affine hyperplane, only vertices on the plane are
needed to represent the point. -/
theorem affine_basis_support_slice {I : Type*} [Fintype I] (b : AffineBasis I ℝ E)
    (f : E →ᵃ[ℝ] ℝ) (hf : ∀ i, 0 ≤ f (b i)) {x : E}
    (hx : x ∈ convexHull ℝ (range b)) (hz : f x = 0) :
    x ∈ convexHull ℝ (b '' {i | f (b i) = 0}) := by
  classical
  let w (i : I) := b.coord i x
  have hw : ∑ i, w i = 1 := b.sum_coord_apply_eq_one x
  have hnon (i : I) : 0 ≤ w i := by
    rw [b.convexHull_eq_nonneg_coord] at hx
    exact hx i
  have hx' : ∑ i, w i • b i = x := b.linear_combination_coord_eq_self x
  have he : ∑ i, w i * f (b i) = 0 := by
    have hh := Finset.map_affineCombination (s := Finset.univ) b w hw f
    rw [show Finset.univ.affineCombination ℝ b w = x from b.affineCombination_coord_eq_self x,
      Finset.affineCombination_eq_linear_combination _ _ _ hw, hz] at hh
    exact hh.symm
  have hw0 (i : I) (hi : f (b i) ≠ 0) : w i = 0 := by
    have hh := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (hnon i) (hf i))).mp he
    exact (mul_eq_zero.mp (hh i (Finset.mem_univ _))).resolve_right hi
  let S : Finset I := Finset.univ.filter (fun i => f (b i) = 0)
  have hsub : S ⊆ Finset.univ := Finset.filter_subset _ _
  have hs : ∑ i ∈ S, w i = 1 := by
    rw [Finset.sum_subset hsub,hw]
    intro i _ hi
    apply hw0
    simpa [S] using hi
  have he' : ∑ i ∈ S, w i • b i = x := by
    rw [Finset.sum_subset hsub,hx']
    intro i _ hi
    rw [hw0 i (by simpa [S] using hi),zero_smul]
  rw [← he']
  apply (convex_convexHull ℝ _).sum_mem (fun i _ => hnon i) hs
  intro i hi
  exact subset_convexHull ℝ _ ⟨i, (Finset.mem_filter.mp hi).2,rfl⟩

end KiwiLean.Wave4_5

namespace KiwiLean.Wave4_5
open Set Filter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- At the centroid of a face, each of its vertices has equal positive
barycentric weight in any full cell containing the face. -/
theorem coord_face_centroid {I : Type*} [DecidableEq E] (b : AffineBasis I ℝ E)
    {s : Finset E} (hs : s.Nonempty) (hb : (s : Set E) ⊆ range b) (j : I) :
    b.coord j (s.centroid ℝ id) = if b j ∈ s then (s.card : ℝ)⁻¹ else 0 := by
  classical
  let w := s.centroidWeights ℝ
  have hw : s.sum w = 1 := s.sum_centroidWeights_eq_one_of_nonempty ℝ hs
  unfold Finset.centroid
  rw [Finset.map_affineCombination s id w hw, Finset.affineCombination_eq_linear_combination _ _ _ hw]
  by_cases hj : b j ∈ s
  · rw [ite_eq_left hj, Finset.sum_eq_single (b j)]
    · simp
    · intro v hv hne
      obtain ⟨i,rfl⟩ := hb hv
      have hh : j ≠ i := fun hi => hne (by rw [hi])
      simp [b.coord_apply_ne hh]
    · exact fun hn => (hn hj).elim
  · rw [ite_eq_right hj]
    apply Finset.sum_eq_zero
    intro v hv
    obtain ⟨i,rfl⟩ := hb hv
    have hh : j ≠ i := fun h => hj (h.symm ▸ hv)
    simp [b.coord_apply_ne hh]

variable [FiniteDimensional ℝ E]

/-- Top cells can be enumerated as affine bases in a common index type. -/
noncomputable def cellBasis (K : Geometry.SimplicialComplex ℝ E) (t : Finset E)
    (ht : t ∈ K.faces) (hc : t.card = Module.finrank ℝ E + 1) :
    AffineBasis (Fin (Module.finrank ℝ E + 1)) ℝ E := by
  classical
  have hi := K.indep ht
  have hcard : Fintype.card t = Module.finrank ℝ E + 1 := by simpa using hc
  let b₀ : AffineBasis t ℝ E :=
    ⟨Subtype.val, hi, (AffineIndependent.affineSpan_eq_top_iff_card_eq_finrank_add_one hi).mpr hcard⟩
  let e : t ≃ Fin (Module.finrank ℝ E + 1) :=
    Fintype.equivOfCardEq (by simpa using hcard)
  exact b₀.reindex e

theorem range_cellBasis (K : Geometry.SimplicialComplex ℝ E) (t : Finset E)
    (ht : t ∈ K.faces) (hc : t.card = Module.finrank ℝ E + 1) :
    range (cellBasis K t ht hc) = (t : Set E) := by
  classical
  rw [cellBasis, AffineBasis.coe_reindex, EquivLike.range_comp]
  change range ((↑) : t → E) = (t : Set E)
  ext v
  simp

/-- An available side of a genuine facet of a finite geometric simplex
triangulation contains exactly one incident top cell. -/
theorem unique_geometric_incidence
    (K : Geometry.SimplicialComplex ℝ E) (hfin : K.faces.Finite)
    (hc : Convex ℝ K.space) (hci : (interior K.space).Nonempty)
    {s t₀ : Finset E} (hst₀ : s ⊆ t₀) (ht₀ : t₀ ∈ K.faces)
    (hd₀ : t₀.card = Module.finrank ℝ E + 1)
    (hs : s.Nonempty) (hds : s.card = Module.finrank ℝ E)
    (f : E →ᵃ[ℝ] ℝ) (hf : ∀ v ∈ s, f v = 0)
    {z : E} (hz : z ∈ K.space) (hfz : 0 < f z) :
    ∃! t : {t : Finset E // t ∈ K.faces ∧ t.card = Module.finrank ℝ E + 1},
      s ⊆ t.val ∧ ∃ v ∈ t.val, 0 < f v := by
  classical
  let T := {t : Finset E // t ∈ K.faces ∧ t.card = Module.finrank ℝ E + 1}
  have hT : ({t : Finset E | t ∈ K.faces ∧ t.card = Module.finrank ℝ E + 1} : Set _).Finite :=
    hfin.subset (fun _ h => h.1)
  let : Fintype T := hT.fintype
  let b (t : T) := cellBasis K t.val t.2.1 t.2.2
  have br (t : T) : range (b t) = (t.val : Set E) := range_cellBasis K t.val t.2.1 t.2.2
  let x := s.centroid ℝ id
  have hxs : x ∈ convexHull ℝ (s : Set E) := Finset.centroid_mem_convexHull s hs
  have hsK : s ∈ K.faces := K.down_closed ht₀ hst₀ hs
  have hx : x ∈ K.space := K.convexHull_subset_space hsK hxs
  have hfx : f x = 0 := affine_zero_on_hull f hf hxs
  let b₀ := cellBasis K t₀ ht₀ hd₀
  have hb₀ : (s : Set E) ⊆ range b₀ := by
    rw [show range b₀ = (t₀ : Set E) from range_cellBasis K t₀ ht₀ hd₀]
    exact hst₀
  have hcp : ∀ y ∈ K.space, ∃ t : T, y ∈ convexHull ℝ (range (b t)) := by
    intro y hy
    obtain ⟨t,ht,hd,hy⟩ := geometric_top_cell_cover K hfin hc hci hy
    refine ⟨⟨t,ht,hd⟩,?_⟩
    rwa [br]
  have hdj {u v : T} (h : u ≠ v) :
      Disjoint (interior (convexHull ℝ (range (b u)))) (interior (convexHull ℝ (range (b v)))) := by
    rw [br,br]
    exact distinct_cells_disjoint_interiors K (b u) u.2.1 v.2.1 (br u).symm
      (u.2.2.trans v.2.2.symm) (fun h' => h (Subtype.ext h'))
  have hcont (t : T) (ht : x ∈ convexHull ℝ (range (b t))) : s ⊆ t.val := by
    refine support_face_of_incident_cell K b₀ hsK t.2.1 hb₀ hxs (br t ▸ ht) ?_
    intro j hj
    rw [show b₀.coord j x = _ from coord_face_centroid b₀ hs hb₀ j, ite_eq_left hj]
    exact inv_ne_zero (by exact_mod_cast (Finset.card_ne_zero.mpr hs))
  have hap (t : T) (ht : x ∈ convexHull ℝ (range (b t))) :
      ∃ j, ∀ i, b t i ∈ s ↔ i ≠ j := by
    have hcard : (t.val \ s).card = 1 := by
      rw [Finset.card_sdiff_of_subset (hcont t ht),t.2.2,hds]
      omega
    obtain ⟨v,hv⟩ := Finset.card_eq_one.mp hcard
    have hvT : v ∈ t.val := (Finset.mem_sdiff.mp (show v ∈ t.val \ s by rw [hv]; simp)).1
    obtain ⟨j,hj⟩ := show v ∈ range (b t) by rwa [br]
    refine ⟨j, fun i => ?_⟩
    have hiT : b t i ∈ t.val := by change b t i ∈ (t.val : Set E); rw [← br t]; exact mem_range_self i
    have hh : b t i ∈ t.val \ s ↔ i=j := by
      rw [hv,Finset.mem_singleton,← hj]
      exact (b t).ind.injective.eq_iff
    simpa [hiT] using not_congr hh
  let a (t : T) : Fin (Module.finrank ℝ E + 1) :=
    if ht : x ∈ convexHull ℝ (range (b t)) then Classical.choose (hap t ht) else 0
  have ha (t : T) (ht : x ∈ convexHull ℝ (range (b t))) (i) :
      b t i ∈ s ↔ i ≠ a t := by
    simpa only [a, dite_eq_left ht] using Classical.choose_spec (hap t ht) i
  have hfd (t : T) (ht : x ∈ convexHull ℝ (range (b t))) :
      (b t).coord (a t) x = 0 ∧ (∀ i, i ≠ a t → 0 < (b t).coord i x) ∧
        (∀ i, i ≠ a t → f (b t i) = 0) ∧ f (b t (a t)) ≠ 0 := by
    have hsub : (s : Set E) ⊆ range (b t) := by rw [br]; exact hcont t ht
    have hw (i) := coord_face_centroid (b t) hs hsub i
    have hi : (0 : ℝ) < (s.card : ℝ)⁻¹ := by
      exact inv_pos.mpr (by exact_mod_cast Finset.card_pos.mpr hs)
    have hzero (i) (hh : i ≠ a t) : f (b t i) = 0 := hf _ ((ha t ht i).mpr hh)
    refine ⟨?_,?_,hzero,?_⟩
    · simpa [x,ha t ht (a t)] using hw (a t)
    · intro i hh
      change 0 < (b t).coord i (s.centroid ℝ id)
      rw [hw i, ite_eq_left ((ha t ht i).mpr hh)]
      exact hi
    · intro hh
      have HE := affine_height_eq_apex_coord (b t) (a t) f hzero
      rw [hh,zero_smul] at HE
      exact hfz.ne' (by simp [HE])
  have heq (t : T) :
      (s ⊆ t.val ∧ ∃ v ∈ t.val, 0 < f v) ↔
      (x ∈ convexHull ℝ (range (b t)) ∧ 0 < f (b t (a t))) := by
    constructor
    · rintro ⟨hsub,v,hvt,hvf⟩
      have ht : x ∈ convexHull ℝ (range (b t)) := by
        rw [br]
        exact convexHull_mono hsub hxs
      obtain ⟨i,rfl⟩ := show v ∈ range (b t) by rwa [br]
      by_cases hi : i = a t
      · exact ⟨ht,hi ▸ hvf⟩
      · exact (hvf.ne' ((hfd t ht).2.2.1 i hi)).elim
    · rintro ⟨ht,ha⟩
      exact ⟨hcont t ht,b t (a t),by change b t (a t) ∈ (t.val : Set E); rw [← br t]; exact mem_range_self _,ha⟩
  exact (existsUnique_congr heq).mpr (unique_incident_cell_on_positive_side b a f hc hcp hdj hx hz hfx hfz hfd)

/-- Even if the input complex does not assert purity, every face lies
in a top simplex: take its centroid and use the face-to-face axiom. -/
theorem every_face_in_top (K : Geometry.SimplicialComplex ℝ E) (hfin : K.faces.Finite)
    (hc : Convex ℝ K.space) (hci : (interior K.space).Nonempty)
    {s : Finset E} (hs : s ∈ K.faces) :
    ∃ t ∈ K.faces, t.card = Module.finrank ℝ E + 1 ∧ s ⊆ t := by
  classical
  have hn := K.nonempty_of_mem_faces hs
  have hx := Finset.centroid_mem_convexHull (R := ℝ) s hn
  obtain ⟨t,ht,hd,hy⟩ := geometric_top_cell_cover K hfin hc hci (K.convexHull_subset_space hs hx)
  obtain ⟨v,hsv,hind,htop⟩ := exists_subset_affineIndependent_affineSpan_eq_top (K.indep hs)
  let b : AffineBasis v ℝ E := ⟨Subtype.val,hind, (by rwa [Subtype.range_coe])⟩
  have hr : range b = v := Subtype.range_coe
  have hb : (s : Set E) ⊆ range b := hr.symm ▸ hsv
  refine ⟨t,ht,hd,support_face_of_incident_cell K b hs ht hb hx hy ?_⟩
  intro j hj
  rw [coord_face_centroid b hn hb j,ite_eq_left hj]
  exact inv_ne_zero (by exact_mod_cast Finset.card_ne_zero.mpr hn)

end KiwiLean.Wave4_5

namespace KiwiLean.Wave4_5
open Set Filter

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Pull a geometric complex back to an injectively embedded affine plane.
The faces are precisely the original faces contained in that plane. -/
noncomputable def affineTrace (K : Geometry.SimplicialComplex ℝ E)
    (g : F →ᵃ[ℝ] E) (hg : Function.Injective g) :
    Geometry.SimplicialComplex ℝ F := by
  classical
  refine {
    faces := {s | s.image g ∈ K.faces}
    indep := ?_
    isRelLowerSet_faces := ?_
    inter_subset_convexHull := ?_ }
  · intro s hs
    change s.image g ∈ K.faces at hs
    refine ⟨Finset.image_nonempty.mp (K.nonempty_of_mem_faces hs), ?_⟩
    intro t hts ht
    exact K.down_closed hs (Finset.image_subset_image hts) (Finset.image_nonempty.mpr ht)
  · intro s hs
    change s.image g ∈ K.faces at hs
    let j : s ↪ s.image g :=
      ⟨fun x => ⟨g x,Finset.mem_image_of_mem _ x.property⟩,
        fun a b hab => Subtype.ext (hg (congrArg Subtype.val hab))⟩
    exact AffineIndependent.of_comp g ((K.indep hs).comp_embedding j)
  · intro s t hs ht x hx
    change s.image g ∈ K.faces at hs
    change t.image g ∈ K.faces at ht
    have H (a : Finset F) : g '' convexHull ℝ (a : Set F) =
        convexHull ℝ (a.image g : Set E) := by
      rw [g.image_convexHull,Finset.coe_image]
    have h₁ : g x ∈ convexHull ℝ (s.image g : Set E) := by
      rw [← H]
      exact mem_image_of_mem _ hx.1
    have h₂ : g x ∈ convexHull ℝ (t.image g : Set E) := by
      rw [← H]
      exact mem_image_of_mem _ hx.2
    have h₃ := K.inter_subset_convexHull hs ht ⟨h₁,h₂⟩
    rw [← Finset.coe_inter, ← Finset.image_inter _ _ hg, ← H] at h₃
    obtain ⟨y,hy,hxy⟩ := h₃
    simpa only [Finset.coe_inter, hg hxy] using hy

theorem affineTrace_finite (K : Geometry.SimplicialComplex ℝ E)
    (g : F →ᵃ[ℝ] E) (hg : Function.Injective g) (hfin : K.faces.Finite) :
    (affineTrace K g hg).faces.Finite := by
  classical
  change {s : Finset F | s.image g ∈ K.faces}.Finite
  exact hfin.preimage (Finset.image_injective hg).injOn

/-- On a supporting plane every point of the original complex lies in a
face entirely on the plane, provided maximal-dimensional cells cover. -/
theorem geometric_support_plane_face [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) (hfin : K.faces.Finite)
    (hc : Convex ℝ K.space) (hci : (interior K.space).Nonempty)
    (f : E →ᵃ[ℝ] ℝ) (hf : ∀ v ∈ K.space, 0 ≤ f v)
    {x : E} (hx : x ∈ K.space) (hfx : f x = 0) :
    ∃ s ∈ K.faces, (∀ v ∈ s, f v = 0) ∧ x ∈ convexHull ℝ (s : Set E) := by
  classical
  obtain ⟨t,ht,hd,hxt⟩ := geometric_top_cell_cover K hfin hc hci hx
  let b := cellBasis K t ht hd
  have br : range b = (t : Set E) := range_cellBasis K t ht hd
  have hbt (i) : b i ∈ (t : Set E) := br ▸ mem_range_self i
  have hh := affine_basis_support_slice b f (fun i => hf _ (K.subset_space ht (hbt i)))
    (br.symm ▸ hxt) hfx
  let s := t.filter (fun v => f v = 0)
  have he : b '' {i | f (b i) = 0} = (s : Set E) := by
    ext v
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact Finset.mem_filter.mpr ⟨hbt i,hi⟩
    · intro hv
      obtain ⟨hvt,hfv⟩ := Finset.mem_filter.mp hv
      obtain ⟨i,rfl⟩ := show v ∈ range b by rwa [br]
      exact ⟨i,hfv,rfl⟩
  rw [he] at hh
  have hs : s.Nonempty := Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp ⟨x,hh⟩)
  exact ⟨s,K.down_closed ht (Finset.filter_subset _ _) hs, fun v hv => (Finset.mem_filter.mp hv).2,hh⟩

/-- The trace fills exactly the intersection of the original triangulation
with the supporting plane, in the chosen affine coordinates. -/
theorem affineTrace_space [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) (hfin : K.faces.Finite)
    (hc : Convex ℝ K.space) (hci : (interior K.space).Nonempty)
    (f : E →ᵃ[ℝ] ℝ) (hf : ∀ v ∈ K.space, 0 ≤ f v)
    (g : F →ᵃ[ℝ] E) (hg : Function.Injective g)
    (hr : range g = {x | f x = 0}) :
    (affineTrace K g hg).space = g ⁻¹' K.space := by
  classical
  ext x
  have H (s : Finset F) : g '' convexHull ℝ (s : Set F) =
      convexHull ℝ (s.image g : Set E) := by
    rw [g.image_convexHull,Finset.coe_image]
  constructor
  · intro hx
    obtain ⟨s,hs,hxs⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hx
    have hh : g x ∈ convexHull ℝ (s.image g : Set E) := H s ▸ mem_image_of_mem _ hxs
    change s.image g ∈ K.faces at hs
    exact K.convexHull_subset_space hs hh
  · intro hx
    have hfx : f (g x) = 0 := by
      change g x ∈ {y | f y = 0}
      rw [← hr]
      exact mem_range_self x
    obtain ⟨s,hs,hfs,hxs⟩ := geometric_support_plane_face K hfin hc hci f hf hx hfx
    let t := s.image (Function.invFun g)
    have ht : t.image g = s := by
      rw [show t = s.image (Function.invFun g) from rfl,Finset.image_image]
      ext v
      constructor
      · intro hv
        obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
        have hwr : w ∈ range g := by rw [hr]; exact hfs w hw
        simpa only [Function.comp_apply, Function.invFun_eq hwr] using hw
      · intro hv
        have hvr : v ∈ range g := by rw [hr]; exact hfs v hv
        exact Finset.mem_image.mpr ⟨v,hv,Function.invFun_eq hvr⟩
    refine Geometry.SimplicialComplex.mem_space_iff.mpr ⟨t,?_ ,?_⟩
    · change t.image g ∈ K.faces
      rwa [ht]
    · rw [← ht, ← H] at hxs
      obtain ⟨y,hy,hxy⟩ := hxs
      exact hg hxy ▸ hy

end KiwiLean.Wave4_5
