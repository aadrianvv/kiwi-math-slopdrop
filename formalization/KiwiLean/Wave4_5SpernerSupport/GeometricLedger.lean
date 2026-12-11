import KiwiLean.Wave4_5SpernerSupport.GeometricIncidence
import KiwiLean.Wave4_5SpernerSupport.FacetLedger
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Order.Hom.Set
import Mathlib.Data.Finset.Sort

/-! Construction of the signed facet ledger from a geometric triangulation. -/

namespace KiwiLean.Wave4_5
open Set Filter

/-- Drop the last barycentric coordinate in each dimension, so passing
to the opposite-first facet amounts to inserting an initial zero. -/
noncomputable def homBary (d : ℕ) : (Fin d → ℝ) →ᵃ[ℝ] (Fin (d+1) → ℝ) where
  toFun v := Fin.snoc v (1 - ∑ i, v i)
  linear := LinearMap.pi (fun i => Fin.lastCases (-∑ j, LinearMap.proj j) (fun j => LinearMap.proj j) i)
  map_vadd' p v := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [Finset.sum_add_distrib, add_comm, sub_eq_add_neg]
      ring
    · simp

theorem homBary_apply {d : ℕ} (x : Fin d → ℝ) :
    homBary d x = Fin.snoc x (1 - ∑ i, x i) := rfl
@[simp] theorem homBary_castSucc {d : ℕ} (x : Fin d → ℝ) (i : Fin d) :
    homBary d x i.castSucc = x i := by simp [homBary_apply]
@[simp] theorem homBary_last {d : ℕ} (x : Fin d → ℝ) :
    homBary d x (Fin.last d) = 1 - ∑ i, x i := by simp [homBary_apply]
@[simp] theorem homBary_sum {d : ℕ} (x : Fin d → ℝ) :
    ∑ i, homBary d x i = 1 := by rw [Fin.sum_univ_castSucc]; simp

/-- Insert the zero first barycentric coordinate. -/
noncomputable def firstFacetChart (d : ℕ) : (Fin d → ℝ) →ₗ[ℝ] (Fin (d+1) → ℝ) where
  toFun v := Fin.cons 0 v
  map_add' u v := by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
  map_smul' c v := by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem firstFacetChart_injective (d : ℕ) : Function.Injective (firstFacetChart d) := by
  intro u v h
  funext i
  exact congrFun h i.succ

@[simp] theorem firstFacetChart_bary_zero {d : ℕ} (v : Fin d → ℝ) :
    homBary (d+1) (firstFacetChart d v) 0 = 0 := by
  change homBary (d+1) (firstFacetChart d v) (Fin.castSucc 0) = 0
  rw [homBary_castSucc]
  rfl

@[simp] theorem firstFacetChart_bary_succ {d : ℕ} (v : Fin d → ℝ) (i : Fin (d+1)) :
    homBary (d+1) (firstFacetChart d v) i.succ = homBary d v i := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [Fin.succ_last,homBary_last,homBary_last,Fin.sum_univ_succ]
    change 1 - (0 + ∑ j, v j) = 1 - ∑ j, v j
    rw [zero_add]
  · rw [← Fin.castSucc_succ,homBary_castSucc,homBary_castSucc]
    rfl

theorem firstFacetChart_range (d : ℕ) :
    range (firstFacetChart d) = {x | homBary (d+1) x 0 = 0} := by
  ext x
  constructor
  · rintro ⟨v,rfl⟩
    exact firstFacetChart_bary_zero v
  · intro hx
    refine ⟨fun i => x i.succ, ?_⟩
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · change 0 = x 0
      have hh : homBary (d+1) x (Fin.castSucc 0) = 0 := hx
      exact (homBary_castSucc x 0 ▸ hh).symm
    · rfl

theorem baryMatrix_nonzero_of_affineIndependent {d : ℕ} (w : Fin (d+1) → (Fin d → ℝ))
    (h : AffineIndependent ℝ w) : (BaryMatrix (homBary d) w).det ≠ 0 := by
  let A := BaryMatrix (homBary d) w
  have ha : LinearIndependent ℝ A.col := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc' (i : Fin (d+1)) : ∑ j, c j * homBary d (w j) i = 0 := by
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.col, Matrix.transpose_apply, A,
        BaryMatrix] using congrFun hc i
    have hsum : ∑ j, c j = 0 := by
      calc
        ∑ j, c j = ∑ j, ∑ i, c j * homBary d (w j) i := by
          simp [← Finset.mul_sum]
        _ = ∑ i, ∑ j, c j * homBary d (w j) i := Finset.sum_comm
        _ = 0 := by simp [hc']
    have hv : ∑ j, c j • w j = 0 := by
      funext i
      simpa [Finset.sum_apply] using hc' i.castSucc
    have hz : Finset.univ.weightedVSub w c = 0 := by
      rw [Finset.weightedVSub_eq_linear_combination _ hsum, hv]
    exact fun i => h Finset.univ c hsum hz i (Finset.mem_univ _)
  have hu : IsUnit A := Matrix.mulVec_injective_iff_isUnit.mp (Matrix.mulVec_injective_iff.mpr ha)
  exact ((Matrix.isUnit_iff_isUnit_det A).mp hu).ne_zero

def homRegion (d : ℕ) : Set (Fin d → ℝ) :=
  {x | ∀ i, 0 ≤ homBary d x i}

theorem homRegion_convex (d : ℕ) : Convex ℝ (homRegion d) := by
  have he : homRegion d = ⋂ i : Fin (d+1),
      ((LinearMap.proj i : (Fin (d+1) → ℝ) →ₗ[ℝ] ℝ).toAffineMap.comp (homBary d)) ⁻¹' Ici 0 := by
    ext x; simp [homRegion]
  rw [he]
  exact convex_iInter (fun _ => (convex_Ici (0:ℝ)).affine_preimage _)

open scoped Topology in
theorem homRegion_nonempty_interior (d : ℕ) : (interior (homRegion d)).Nonempty := by
  let x : Fin d → ℝ := fun _ => (d+1:ℝ)⁻¹
  have hpos : ∀ i, 0 < homBary d x i := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [homBary_last]
      simp only [x,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin]
      have hp : (0:ℝ) < d+1 := by positivity
      have hh : (1:ℝ) - (d:ℝ)*((d:ℝ)+1)⁻¹ = ((d:ℝ)+1)⁻¹ := by field_simp; ring
      rw [hh]
      exact inv_pos.mpr hp
    · rw [homBary_castSucc]
      exact inv_pos.mpr (by positivity)
  have he : ∀ᶠ y in 𝓝 x, ∀ i, 0 < homBary d y i := by
    rw [Filter.eventually_all]
    intro i
    have hc : Continuous (fun y => homBary d y i) :=
      (continuous_apply i).comp (homBary d).continuous_of_finiteDimensional
    exact hc.continuousAt.eventually (lt_mem_nhds (hpos i))
  refine ⟨x,mem_interior_iff_mem_nhds.mpr ?_⟩
  exact he.mono (fun _ hy i => (hy i).le)

theorem firstFacetChart_preimage_homRegion (d : ℕ) :
    (firstFacetChart d) ⁻¹' (homRegion (d+1)) = homRegion d := by
  ext x
  change (∀ i, 0 ≤ homBary (d+1) (firstFacetChart d x) i) ↔ (∀ i, 0 ≤ homBary d x i)
  constructor
  · intro h i
    simpa only [firstFacetChart_bary_succ] using h i.succ
  · intro h i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simpa only [firstFacetChart_bary_succ] using h j

theorem affineTrace_homRegion {d : ℕ}
    (K : Geometry.SimplicialComplex ℝ (Fin (d+1) → ℝ)) (hfin : K.faces.Finite)
    (hs : K.space = homRegion (d+1)) :
    (affineTrace K (firstFacetChart d).toAffineMap (firstFacetChart_injective d)).space =
      homRegion d := by
  let f : (Fin (d+1) → ℝ) →ᵃ[ℝ] ℝ :=
    (LinearMap.proj 0 : (Fin (d+2) → ℝ) →ₗ[ℝ] ℝ).toAffineMap.comp (homBary (d+1))
  have hf (v) (hv : v ∈ K.space) : 0 ≤ f v := by
    rw [hs] at hv
    exact hv 0
  have h := affineTrace_space K hfin (hs.symm ▸ homRegion_convex (d+1))
    (hs.symm ▸ homRegion_nonempty_interior (d+1)) f hf (firstFacetChart d).toAffineMap
    (firstFacetChart_injective d) (firstFacetChart_range d)
  rw [hs] at h
  exact h.trans (firstFacetChart_preimage_homRegion d)

end KiwiLean.Wave4_5

namespace KiwiLean.Wave4_5
open Set Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A nonnegative affine function vanishes at a face centroid iff it
vanishes on the whole vertex set. -/
theorem affine_centroid_zero_iff (f : E →ᵃ[ℝ] ℝ) {s : Finset E}
    (hs : s.Nonempty) (hf : ∀ v ∈ s, 0 ≤ f v) :
    f (s.centroid ℝ id) = 0 ↔ ∀ v ∈ s, f v = 0 := by
  let w := s.centroidWeights ℝ
  have hw : s.sum w = 1 := s.sum_centroidWeights_eq_one_of_nonempty ℝ hs
  have hp : (0 : ℝ) < (s.card : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast Finset.card_pos.mpr hs)
  unfold Finset.centroid
  rw [Finset.map_affineCombination s id w hw,Finset.affineCombination_eq_linear_combination _ _ _ hw]
  change ∑ v ∈ s, w v * f v = 0 ↔ _
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun v hv => mul_nonneg (by simp [w]) (hf v hv))]
  constructor
  · intro h v hv
    exact (mul_eq_zero.mp (h v hv)).resolve_left (by simpa [w] using hp.ne')
  · intro h v hv
    simp [h v hv]

noncomputable def homCoord (d : ℕ) (i : Fin (d+1)) : (Fin d → ℝ) →ᵃ[ℝ] ℝ :=
  (LinearMap.proj i : (Fin (d+1) → ℝ) →ₗ[ℝ] ℝ).toAffineMap.comp (homBary d)

theorem mem_interior_homRegion_of_pos {d : ℕ} {x : Fin d → ℝ}
    (h : ∀ i, 0 < homBary d x i) : x ∈ interior (homRegion d) := by
  have he : ∀ᶠ y in 𝓝 x, ∀ i, 0 < homBary d y i := by
    rw [Filter.eventually_all]
    intro i
    have hc : Continuous (fun y => homBary d y i) :=
      (continuous_apply i).comp (homBary d).continuous_of_finiteDimensional
    exact hc.continuousAt.eventually (lt_mem_nhds (h i))
  exact mem_interior_iff_mem_nhds.mpr (he.mono (fun _ hy i => (hy i).le))

theorem face_centroid_interior_of_not_outer {d : ℕ} {s : Finset (Fin d → ℝ)}
    (hs : s.Nonempty) (hv : ∀ v ∈ s, v ∈ homRegion d)
    (hi : ∀ i, ∃ v ∈ s, 0 < homBary d v i) :
    s.centroid ℝ id ∈ interior (homRegion d) := by
  apply mem_interior_homRegion_of_pos
  intro i
  have hc : s.centroid ℝ id ∈ homRegion d :=
    convexHull_min hv (homRegion_convex d) (Finset.centroid_mem_convexHull s hs)
  apply lt_of_le_of_ne (hc i)
  intro he
  have hh := (affine_centroid_zero_iff (homCoord d i) hs (fun v hv' => hv v hv' i)).mp he.symm
  obtain ⟨v,hv',hp⟩ := hi i
  exact hp.ne' (hh v hv')

/-- Around an interior point of any set, an affine function with a nonzero
slope takes values on both sides of its value at that point. -/
theorem affine_both_signs_at_interior {C : Set E} {x : E}
    (hx : x ∈ interior C) (f : E →ᵃ[ℝ] ℝ) (hf : f x = 0)
    {z : E} (hz : f z ≠ 0) : (∃ v ∈ C, 0 < f v) ∧ (∃ v ∈ C, f v < 0) := by
  let g : ℝ →ᵃ[ℝ] E := AffineMap.lineMap x z
  have hgc : Continuous (g : ℝ → E) := by
    change Continuous (fun t : ℝ => AffineMap.lineMap x z t)
    simp only [AffineMap.lineMap_apply_module']
    fun_prop
  have htend : Tendsto g (𝓝 (0:ℝ)) (𝓝 x) := by
    have hh := hgc.continuousAt (x := (0:ℝ))
    rw [ContinuousAt,show g 0 = x from AffineMap.lineMap_apply_zero _ _] at hh
    exact hh
  have H (t : ℝ) : f (g t) = t * f z := by
    have hh := congrArg (fun F : ℝ →ᵃ[ℝ] ℝ => F t) (f.comp_lineMap x z)
    change f (g t) = AffineMap.lineMap (f x) (f z) t at hh
    rw [hh,AffineMap.lineMap_apply_ring,hf,mul_zero,zero_add]
  have hev : ∀ᶠ t : ℝ in 𝓝 (0:ℝ), g t ∈ C :=
    htend.eventually (mem_interior_iff_mem_nhds.mp hx)
  obtain ⟨a,ha,haC⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    (hev.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨b,hb,hbC⟩ := ((show ∀ᶠ t : ℝ in 𝓝[<] 0, t < 0 from self_mem_nhdsWithin).and
    (hev.filter_mono nhdsWithin_le_nhds)).exists
  rcases lt_or_gt_of_ne hz with hh | hh
  · exact ⟨⟨g b,hbC,by rw [H]; exact mul_pos_of_neg_of_neg hb hh⟩,
      ⟨g a,haC,by rw [H]; exact mul_neg_of_pos_of_neg ha hh⟩⟩
  · exact ⟨⟨g a,haC,by rw [H]; exact mul_pos ha hh⟩,
      ⟨g b,hbC,by rw [H]; exact mul_neg_of_neg_of_pos hb hh⟩⟩

end KiwiLean.Wave4_5

namespace KiwiLean.Wave4_5
open Set

variable {V : Type*} [LinearOrder V]

noncomputable def orderedFace (s : Finset V) {d : ℕ} (h : s.card = d) : Fin d → V :=
  s.orderEmbOfFin h

theorem orderedFace_strictMono (s : Finset V) {d : ℕ} (h : s.card = d) :
    StrictMono (orderedFace s h) := (s.orderEmbOfFin h).strictMono

@[simp] theorem range_orderedFace (s : Finset V) {d : ℕ} (h : s.card = d) :
    range (orderedFace s h) = (s : Set V) := s.range_orderEmbOfFin h

theorem facet_range_erase {d : ℕ} {t : Finset V} (ht : t.card = d+1) (j : Fin (d+1)) :
    range (Facet (orderedFace t ht) j) = (t.erase (orderedFace t ht j) : Set V) := by
  let w := orderedFace t ht
  have hw : StrictMono w := orderedFace_strictMono t ht
  change range (w ∘ j.succAbove) = _
  rw [range_comp,Fin.range_succAbove]
  ext v
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact Finset.mem_erase.mpr ⟨fun h => hi (by simpa using hw.injective h),
      t.orderEmbOfFin_mem ht i⟩
  · intro hv
    obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
    obtain ⟨i,rfl⟩ := show v ∈ range w by rwa [range_orderedFace]
    exact ⟨i,by simpa using (fun h => hne (congrArg w h)),rfl⟩

/-- A facet subset of a sorted cell is the sorted list obtained by
dropping the unique complementary vertex. -/
theorem orderedFace_is_facet {d : ℕ} {s t : Finset V}
    (hs : s.card = d) (ht : t.card = d+1) (hst : s ⊆ t) :
    ∃! j : Fin (d+1), Facet (orderedFace t ht) j = orderedFace s hs := by
  classical
  have hh : (t \ s).card = 1 := by rw [Finset.card_sdiff_of_subset hst,ht,hs]; omega
  obtain ⟨v,hv⟩ := Finset.card_eq_one.mp hh
  have hvm : v ∈ t \ s := by rw [hv]; simp
  obtain ⟨j,hj⟩ := show v ∈ range (orderedFace t ht) by
    rw [range_orderedFace]; exact (Finset.mem_sdiff.mp hvm).1
  have hErase : t.erase v = s := by
    ext z
    constructor
    · intro hz
      obtain ⟨hn,htz⟩ := Finset.mem_erase.mp hz
      by_contra hns
      have hh := Finset.mem_sdiff.mpr ⟨htz,hns⟩
      rw [hv,Finset.mem_singleton] at hh
      exact hn hh
    · intro hs'
      exact Finset.mem_erase.mpr ⟨fun he => (Finset.mem_sdiff.mp hvm).2 (he ▸ hs'),hst hs'⟩
  refine ⟨j, ?_, ?_⟩
  · apply StrictMono.eq_of_range_eq
      ((orderedFace_strictMono t ht).comp (Fin.strictMono_succAbove j))
      (orderedFace_strictMono s hs)
    change range (Facet (orderedFace t ht) j) = range (orderedFace s hs)
    rw [facet_range_erase, range_orderedFace, hj, hErase]
  · intro i hi
    have hh := congrArg range hi
    rw [facet_range_erase,range_orderedFace,← hErase,← hj] at hh
    by_contra hne
    have hw := (orderedFace_strictMono t ht).injective
    have him : orderedFace t ht i ∈ (t.erase (orderedFace t ht j) : Set V) :=
      Finset.mem_erase.mpr ⟨fun he => hne (hw he),t.orderEmbOfFin_mem ht i⟩
    rw [← hh] at him
    exact (Finset.mem_erase.mp him).1 rfl

/-- Use a fixed order on the original labels, even after changing affine
coordinates on a boundary face. -/
noncomputable def labeledFace {E : Type*} (e : E ↪ V)
    (s : Finset E) {d : ℕ} (h : s.card = d) : Fin d → V :=
  orderedFace (s.map e) (by simpa using h)

@[simp] theorem range_labeledFace {E : Type*} (e : E ↪ V)
    (s : Finset E) {d : ℕ} (h : s.card = d) :
    range (labeledFace e s h) = e '' (s : Set E) := by
  rw [labeledFace,range_orderedFace,Finset.coe_map]

theorem labeledFace_injective {E : Type*} (e : E ↪ V)
    {s t : Finset E} {d : ℕ} (hs : s.card = d) (ht : t.card = d)
    (h : labeledFace e s hs = labeledFace e t ht) : s = t := by
  have hh := congrArg range h
  simp only [range_labeledFace] at hh
  exact Finset.coe_injective ((Set.image_injective.mpr e.injective) hh)

theorem labeledFace_is_facet {E : Type*} (e : E ↪ V) {d : ℕ} {s t : Finset E}
    (hs : s.card = d) (ht : t.card = d+1) (hst : s ⊆ t) :
    ∃! j : Fin (d+1), Facet (labeledFace e t ht) j = labeledFace e s hs := by
  exact orderedFace_is_facet (by simpa using hs) (by simpa using ht) (Finset.map_subset_map.mpr hst)

/-- Faces keep exactly the same ordered labels under the boundary chart. -/
theorem labeledFace_map {E F : Type*} (j : E ↪ F) (e : F ↪ V)
    (s : Finset E) {d : ℕ} (h : s.card = d) :
    labeledFace (j.trans e) s h = labeledFace e (s.map j) (by simpa using h) := by
  apply StrictMono.eq_of_range_eq
  · exact orderedFace_strictMono _ _
  · exact orderedFace_strictMono _ _
  simp only [range_labeledFace,Finset.coe_map,Function.Embedding.trans_apply]
  exact (Set.image_image _ _ _).symm

end KiwiLean.Wave4_5

namespace KiwiLean.Wave4_5
open Set Filter

/-- All relevant facet signs in a geometric subdivision. A facet not
lying in any outer face has one cell on either side. An outer-first
facet has one incident cell in total, on the positive-coordinate side. -/
theorem geometric_facet_sign_cases {d : ℕ} (K : Geometry.SimplicialComplex ℝ (Fin (d+1) → ℝ))
    (hfin : K.faces.Finite) (hK : K.space = homRegion (d+1))
    {s t₀ : Finset (Fin (d+1) → ℝ)} (hst : s ⊆ t₀) (ht : t₀ ∈ K.faces)
    (htd : t₀.card = d+2) (hsd : s.card = d+1)
    (f : (Fin (d+1) → ℝ) →ᵃ[ℝ] ℝ) (hf : ∀ v ∈ s, f v = 0)
    {z : Fin (d+1) → ℝ} (hz : f z ≠ 0)
    (hother : ∀ i : Fin (d+1), ∃ v ∈ s, 0 < homBary (d+1) v i.succ) :
    let T := {t : Finset (Fin (d+1) → ℝ) // t ∈ K.faces ∧ t.card = Module.finrank ℝ (Fin (d+1) → ℝ) + 1}
    let P (t : T) := s ⊆ t.val
    let pos (t : T) := ∃ v ∈ t.val, 0 < f v
    let neg (t : T) := ∃ v ∈ t.val, f v < 0
    ((∃ v ∈ s, 0 < homBary (d+1) v 0) ∧ (∃! t, P t ∧ pos t) ∧ (∃! t, P t ∧ neg t)) ∨
      ((∀ v ∈ s, homBary (d+1) v 0 = 0) ∧ (∃! t, P t) ∧
        ∀ t, P t → ∃ v ∈ t.val, 0 < homBary (d+1) v 0) := by
  classical
  dsimp only
  have hc : Convex ℝ K.space := hK.symm ▸ homRegion_convex (d+1)
  have hi : (interior K.space).Nonempty := hK.symm ▸ homRegion_nonempty_interior (d+1)
  have hs : s.Nonempty := Finset.card_pos.mp (by omega)
  have htd' : t₀.card = Module.finrank ℝ (Fin (d+1) → ℝ) + 1 := by simpa using htd
  have hsd' : s.card = Module.finrank ℝ (Fin (d+1) → ℝ) := by simpa using hsd
  have hv (v) (hv : v ∈ s) : v ∈ homRegion (d+1) := hK ▸ K.subset_space ht (hst hv)
  by_cases h : ∃ v ∈ s, 0 < homBary (d+1) v 0
  · left
    have hc' : s.centroid ℝ id ∈ interior K.space := by
      rw [hK]
      refine face_centroid_interior_of_not_outer hs hv ?_
      intro i
      exact Fin.cases h hother i
    obtain ⟨⟨p,hp,hfp⟩,⟨n,hn,hfn⟩⟩ := affine_both_signs_at_interior hc' f
      (affine_zero_on_hull f hf (Finset.centroid_mem_convexHull s hs)) hz
    refine ⟨h,?_,?_⟩
    · simpa using unique_geometric_incidence K hfin hc hi hst ht htd' hs hsd' f hf hp hfp
    · have hneg : ∀ v ∈ s, (-f) v = 0 := by intro v hv; simp [hf v hv]
      have hnp : 0 < (-f) n := by simpa using hfn
      simpa using unique_geometric_incidence K hfin hc hi hst ht htd' hs hsd' (-f) hneg hn hnp
  · right
    let f₀ := homCoord (d+1) 0
    have hzero (v) (hvs : v ∈ s) : f₀ v = 0 := by
      apply le_antisymm _ (hv v hvs 0)
      exact le_of_not_gt (fun hp => h ⟨v,hvs,hp⟩)
    have hq : (fun _ : Fin (d+1) => ((d:ℝ)+2)⁻¹) ∈ homRegion (d+1) := by
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [homBary_last]
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
        have hh : (1:ℝ) - ((d:ℝ)+1)*((d:ℝ)+2)⁻¹ = ((d:ℝ)+2)⁻¹ := by field_simp; ring
        rw [hh]
        positivity
      · rw [homBary_castSucc]
        positivity
    have hqp : f₀ (fun _ => ((d:ℝ)+2)⁻¹) > 0 := by
      change 0 < homBary (d+1) (fun _ => ((d:ℝ)+2)⁻¹) (Fin.castSucc 0)
      rw [homBary_castSucc]
      positivity
    have hU := unique_geometric_incidence K hfin hc hi hst ht htd' hs hsd' f₀ hzero
      (hK.symm ▸ hq) hqp
    have hpos (t : {t : Finset (Fin (d+1) → ℝ) // t ∈ K.faces ∧ t.card = Module.finrank ℝ (Fin (d+1) → ℝ) + 1}) :
        ∃ v ∈ t.val, 0 < f₀ v := by
      by_contra! hh
      let bt := cellBasis K t.val t.2.1 (by simpa using t.2.2)
      have hr : range bt = (t.val : Set _) := range_cellBasis K t.val t.2.1 _
      have hf0 : f₀ = 0 := by
        apply AffineMap.ext_on bt.tot
        intro v hv'
        rw [hr] at hv'
        exact le_antisymm (hh v hv') (by
          change 0 ≤ homBary (d+1) v 0
          exact (hK ▸ K.subset_space t.2.1 hv' : v ∈ homRegion (d+1)) 0)
      rw [hf0] at hqp
      simp at hqp
    have hU' : ∃! t : {t : Finset (Fin (d+1) → ℝ) // t ∈ K.faces ∧ t.card = Module.finrank ℝ (Fin (d+1) → ℝ) + 1}, s ⊆ t.val := by
      apply (existsUnique_congr (fun t => and_iff_left (hpos t))).mp
      exact hU
    exact ⟨hzero,hU',fun t _ => hpos t⟩

end KiwiLean.Wave4_5

namespace KiwiLean.Wave4_5
open Set

variable {E V : Type*} [LinearOrder V]

noncomputable def orderedCells (e : E ↪ V)
    (C : Finset (Finset E)) {n : ℕ} (hC : ∀ s ∈ C, s.card = n) :
    Finset (Fin n → V) := by
  classical
  exact C.attach.image (fun s => labeledFace e s.val (hC s.val s.property))

theorem mem_orderedCells_iff (e : E ↪ V) (C : Finset (Finset E)) {n : ℕ}
    (hC : ∀ s ∈ C, s.card = n) (w : Fin n → V) :
    w ∈ orderedCells e C hC ↔ ∃ s, ∃ hs : s ∈ C, labeledFace e s (hC s hs) = w := by
  classical
  unfold orderedCells
  constructor
  · intro h
    obtain ⟨s,_,he⟩ := Finset.mem_image.mp h
    exact ⟨s.val,s.property,he⟩
  · rintro ⟨s,hs,rfl⟩
    exact Finset.mem_image.mpr ⟨⟨s,hs⟩,Finset.mem_attach _ _,rfl⟩

theorem facet_labeledFace_exists_erase [DecidableEq E] (e : E ↪ V) {t : Finset E} {d : ℕ}
    (ht : t.card=d+1) (j : Fin (d+1)) :
    ∃ v ∈ t, ∃ hc : (t.erase v).card = d,
      e v = labeledFace e t ht j ∧ Facet (labeledFace e t ht) j = labeledFace e (t.erase v) hc := by
  classical
  let w := labeledFace e t ht
  have hh : w j ∈ e '' (t : Set E) := range_labeledFace e t ht ▸ mem_range_self j
  obtain ⟨v,hv,he⟩ := hh
  have hc : (t.erase v).card = d := by rw [Finset.card_erase_of_mem hv,ht]; omega
  refine ⟨v,hv,hc,he,?_⟩
  apply StrictMono.eq_of_range_eq ((orderedFace_strictMono _ _).comp (Fin.strictMono_succAbove j))
    (orderedFace_strictMono _ _)
  change range (Facet (orderedFace (t.map e) (by simpa using ht)) j) =
    range (labeledFace e (t.erase v) hc)
  rw [facet_range_erase, range_labeledFace]
  change ((t.map e).erase (w j) : Set V) = e '' (t.erase v : Set E)
  rw [← he]
  ext u
  constructor
  · intro hu
    obtain ⟨hne,hum⟩ := Finset.mem_erase.mp hu
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hum
    exact ⟨y,Finset.mem_erase.mpr ⟨fun h => hne (congrArg e h),hy⟩,rfl⟩
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨hn,hty⟩ := Finset.mem_erase.mp hy
    exact Finset.mem_erase.mpr ⟨fun h => hn (e.injective h),Finset.mem_map.mpr ⟨y,hty,rfl⟩⟩

/-- An ordered facet incidence remembers the unique missing vertex. -/
theorem facet_labeledFace_complement [DecidableEq E] (e : E ↪ V) {s t : Finset E} {d : ℕ}
    (hs : s.card = d) (ht : t.card=d+1) (j : Fin (d+1))
    (ha : Facet (labeledFace e t ht) j = labeledFace e s hs) :
    ∃ v ∈ t, t.erase v = s ∧ e v = labeledFace e t ht j := by
  classical
  obtain ⟨v,hv,hc,he,hf⟩ := facet_labeledFace_exists_erase e ht j
  exact ⟨v,hv,labeledFace_injective e hc hs (hf.symm.trans ha),he⟩

omit [LinearOrder V] in
theorem mem_oriented_facetIncidences {d : ℕ} (W : Finset (Fin (d+2) → V))
    (p : V → Fin (d+2) → ℝ) (a : Fin (d+1) → V) (w : Fin (d+2) → V) (j : Fin (d+2)) :
    (w,j) ∈ facetIncidences (orientedChain W p) a ↔ w ∈ W ∧ Facet w j = a := by
  classical
  unfold facetIncidences
  constructor
  · intro hh
    obtain ⟨hl,hr⟩ := Finset.mem_filter.mp hh
    exact ⟨(Finset.mem_product.mp hl).1,hr⟩
  · rintro ⟨hw,hf⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hw,Finset.mem_univ _⟩,hf⟩

/-- Every top cell containing a facet contributes precisely one ordered
incidence; no extra indexing multiplicities enter the signed ledger. -/
noncomputable def orderedIncidenceEquiv {d : ℕ} (e : E ↪ V)
    (C : Finset (Finset E)) (hC : ∀ t ∈ C, t.card = d+2)
    (s : Finset E) (hs : s.card = d+1) (p : V → Fin (d+2) → ℝ) :
    {t : Finset E // t ∈ C ∧ s ⊆ t} ≃
      ↥(facetIncidences (orientedChain (orderedCells e C hC) p) (labeledFace e s hs)) := by
  classical
  let T := {t : Finset E // t ∈ C ∧ s ⊆ t}
  let idx (t : T) : Fin (d+2) :=
    Classical.choose (labeledFace_is_facet e hs (hC t.val t.2.1) t.2.2)
  have hi (t : T) :
      Facet (labeledFace e t.val (hC t.val t.2.1)) (idx t) = labeledFace e s hs :=
    (Classical.choose_spec (labeledFace_is_facet e hs (hC t.val t.2.1) t.2.2)).1
  let f (t : T) :
      ↥(facetIncidences (orientedChain (orderedCells e C hC) p) (labeledFace e s hs)) :=
    ⟨(labeledFace e t.val (hC t.val t.2.1),idx t),
      (mem_oriented_facetIncidences _ _ _ _ _).mpr
        ⟨(mem_orderedCells_iff e C hC _).mpr ⟨t.val,t.2.1,rfl⟩,hi t⟩⟩
  apply Equiv.ofBijective f
  constructor
  · intro t u he
    apply Subtype.ext
    apply labeledFace_injective e (hC t.val t.2.1) (hC u.val u.2.1)
    exact congrArg (fun w => w.val.1) he
  · rintro ⟨⟨w,j⟩,h⟩
    obtain ⟨hw,hf⟩ := (mem_oriented_facetIncidences _ _ _ _ _).mp h
    obtain ⟨t,ht,rfl⟩ := (mem_orderedCells_iff e C hC _).mp hw
    obtain ⟨v,hv,he,_⟩ := facet_labeledFace_complement e hs (hC t ht) j hf
    let u : T := ⟨t,ht,he ▸ Finset.erase_subset _ _⟩
    refine ⟨u,Subtype.ext (Prod.ext rfl ?_)⟩
    symm
    exact (Classical.choose_spec (labeledFace_is_facet e hs (hC t ht) u.2.2)).2 j hf

@[simp] theorem orderedIncidenceEquiv_fst {d : ℕ} (e : E ↪ V)
    (C : Finset (Finset E)) (hC : ∀ t ∈ C, t.card = d+2)
    (s : Finset E) (hs : s.card = d+1) (p : V → Fin (d+2) → ℝ)
    (t : {t : Finset E // t ∈ C ∧ s ⊆ t}) :
    (orderedIncidenceEquiv e C hC s hs p t).val.1 = labeledFace e t.val (hC t.val t.2.1) :=
  rfl

theorem orderedIncidenceEquiv_missing {d : ℕ} [DecidableEq E] (e : E ↪ V)
    (C : Finset (Finset E)) (hC : ∀ t ∈ C, t.card = d+2)
    (s : Finset E) (hs : s.card = d+1) (p : V → Fin (d+2) → ℝ)
    (t : {t : Finset E // t ∈ C ∧ s ⊆ t}) :
    let a := (orderedIncidenceEquiv e C hC s hs p t).val
    ∃ v ∈ t.val, t.val.erase v = s ∧ e v = a.1 a.2 := by
  intro a
  have ha := (mem_oriented_facetIncidences _ _ _ a.1 a.2).mp
    (orderedIncidenceEquiv e C hC s hs p t).property
  have hfst : a.1 = labeledFace e t.val (hC t.val t.2.1) :=
    orderedIncidenceEquiv_fst e C hC s hs p t
  rw [hfst] at ha
  obtain ⟨v,hv,he,hf⟩ := facet_labeledFace_complement e hs (hC t.val t.2.1) a.2 ha.2
  exact ⟨v,hv,he,hf.trans (congrFun hfst.symm a.2)⟩

end KiwiLean.Wave4_5

namespace KiwiLean.Wave4_5
open Set

/-- Turn the exact one- or two-sided geometric incidence count into the
existing algebraic signed facet certificate. -/
theorem localFacetIncidence_of_side_counts {V : Type*} {d : ℕ}
    (S : Finset (Fin (d+2) → V)) (p : V → Fin (d+2) → ℝ)
    (T : Finset (Fin (d+1) → V)) (a : Fin (d+1) → V)
    (h :
      let I := facetIncidences (orientedChain S p) a
      let F (e : (Fin (d+2) → V) × Fin (d+2)) := (BaryMatrix p (coned e.1 e.2)).det
      (I = ∅ ∧ a ∉ T) ∨
      (a ∉ T ∧ (∃! e : I, 0 < F e) ∧ (∃! e : I, F e < 0) ∧ ∀ e : I, F e ≠ 0) ∨
      (a ∈ T ∧ (∃! _e : I, True) ∧ (∀ e : I, 0 < p (e.val.1 e.val.2) 0) ∧ ∀ j, p (a j) 0 = 0)) :
    LocalFacetIncidence S p T a := by
  classical
  dsimp only at h
  let I := facetIncidences (orientedChain S p) a
  let F (e : (Fin (d+2) → V) × Fin (d+2)) := (BaryMatrix p (coned e.1 e.2)).det
  change _ ∨ _ ∨ _ at h
  rcases h with hz | ⟨hT,⟨ep,hp,up⟩,⟨en,hn,un⟩,hne⟩ | ⟨hT,⟨e,_,u⟩,he,hz⟩
  · exact Or.inl hz
  · right; left
    have hh : ep.val ≠ en.val := by
      intro h
      change 0 < F ep.val at hp
      change F en.val < 0 at hn
      rw [h] at hp
      exact lt_asymm hp hn
    refine ⟨ep.val,en.val,hh,?_,hT,hp,hn⟩
    change I = _
    ext v
    constructor
    · intro hv
      let w : I := ⟨v,hv⟩
      rcases lt_or_gt_of_ne (hne w) with H | H
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (congrArg Subtype.val (un w H))))
      · exact Finset.mem_insert.mpr (Or.inl (congrArg Subtype.val (up w H)))
    · intro hv
      rcases Finset.mem_insert.mp hv with h | h
      · rw [h]; exact ep.property
      · rw [Finset.mem_singleton.mp h]; exact en.property
  · right; right
    refine ⟨e.val,?_,hT,he e,hz⟩
    change I = _
    ext v
    constructor
    · intro hv
      exact Finset.mem_singleton.mpr (congrArg Subtype.val (u ⟨v,hv⟩ trivial))
    · intro hv
      rw [Finset.mem_singleton.mp hv]
      exact e.property

end KiwiLean.Wave4_5

namespace KiwiLean.Wave4_5
open Set

variable {E V : Type*} [LinearOrder V]

noncomputable def regionCells {F : Type*} [AddCommGroup F] [Module ℝ F]
    (K : Geometry.SimplicialComplex ℝ F) (hfin : K.faces.Finite) (n : ℕ) :
    Finset (Finset F) := by
  classical
  exact hfin.toFinset.filter (fun t => t.card = n)

@[simp] theorem mem_regionCells {F : Type*} [AddCommGroup F] [Module ℝ F]
    (K : Geometry.SimplicialComplex ℝ F) (hfin : K.faces.Finite) (n : ℕ) (t : Finset F) :
    t ∈ regionCells K hfin n ↔ t ∈ K.faces ∧ t.card = n := by
  classical
  simp [regionCells]

noncomputable def regionOrderedCells {F : Type*} [AddCommGroup F] [Module ℝ F]
    (K : Geometry.SimplicialComplex ℝ F) (hfin : K.faces.Finite) (n : ℕ) (e : F ↪ V) :
    Finset (Fin n → V) :=
  orderedCells e (regionCells K hfin n) (fun t ht => ((mem_regionCells K hfin n t).mp ht).2)

theorem mem_regionOrderedCells {F : Type*} [AddCommGroup F] [Module ℝ F]
    (K : Geometry.SimplicialComplex ℝ F) (hfin : K.faces.Finite) (n : ℕ) (e : F ↪ V)
    (w : Fin n → V) :
    w ∈ regionOrderedCells K hfin n e ↔
      ∃ s ∈ K.faces, ∃ hc : s.card = n, labeledFace e s hc = w := by
  rw [regionOrderedCells,mem_orderedCells_iff]
  constructor
  · rintro ⟨s,hs,rfl⟩
    exact ⟨s,((mem_regionCells K hfin n s).mp hs).1,((mem_regionCells K hfin n s).mp hs).2,rfl⟩
  · rintro ⟨s,hs,hc,rfl⟩
    exact ⟨s,(mem_regionCells K hfin n s).mpr ⟨hs,hc⟩,rfl⟩

theorem lift_finset_into_embedding {F : Type*} [Nonempty F]
    (j : F ↪ E) (s : Finset E) (hs : (s : Set E) ⊆ range j) :
    ∃ t : Finset F, t.map j = s := by
  classical
  refine ⟨s.image (Function.invFun j),?_⟩
  rw [Finset.map_eq_image,Finset.image_image]
  ext v
  constructor
  · intro hv
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
    simpa only [Function.comp_apply, Function.invFun_eq (hs hw)] using hw
  · intro hv
    exact Finset.mem_image.mpr ⟨v,hv,Function.invFun_eq (hs hv)⟩

/-- Child facets and boundary facets have identical ordered labels. -/
theorem mem_ordered_trace_iff {d : ℕ}
    (K : Geometry.SimplicialComplex ℝ (Fin (d+1) → ℝ)) (hfin : K.faces.Finite)
    (e : (Fin (d+1) → ℝ) ↪ V) {s : Finset (Fin (d+1) → ℝ)} (hs : s ∈ K.faces)
    (hcard : s.card = d+1) :
    let j : (Fin d → ℝ) ↪ (Fin (d+1) → ℝ) := ⟨firstFacetChart d,firstFacetChart_injective d⟩
    let L := affineTrace K (firstFacetChart d).toAffineMap (firstFacetChart_injective d)
    labeledFace e s hcard ∈ regionOrderedCells L
      (affineTrace_finite K (firstFacetChart d).toAffineMap (firstFacetChart_injective d) hfin)
      (d+1) (j.trans e) ↔ ∀ v ∈ s, homBary (d+1) v 0 = 0 := by
  classical
  intro j L
  let hL := affineTrace_finite K (firstFacetChart d).toAffineMap (firstFacetChart_injective d) hfin
  change _ ∈ regionOrderedCells L hL (d+1) (j.trans e) ↔ _
  rw [mem_regionOrderedCells]
  have hr : range j = {x | homBary (d+1) x 0 = 0} := firstFacetChart_range d
  constructor
  · rintro ⟨t,ht,htc,hl⟩
    have hc' : (t.map j).card = d+1 := by simpa using htc
    have he := labeledFace_map j e t htc
    have hh := labeledFace_injective e hcard hc' (hl.symm.trans he)
    intro v hv
    have hvr : v ∈ range j := by
      rw [hh] at hv
      obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp hv
      exact mem_range_self u
    rw [hr] at hvr
    exact hvr
  · intro hz
    obtain ⟨t,ht⟩ := lift_finset_into_embedding j s (fun v hv => by rw [hr]; exact hz v hv)
    have htc : t.card=d+1 := by
      rw [← Finset.card_map (f := j),ht,hcard]
    refine ⟨t,?_,htc,?_⟩
    · unfold L affineTrace
      change @Finset.image _ _ (Classical.decEq _) j t ∈ K.faces
      have hh : @Finset.image _ _ (Classical.decEq _) j t = s := by
        let : DecidableEq (Fin (d+1) → ℝ) := Classical.decEq _
        ext v
        rw [← ht,Finset.mem_image,Finset.mem_map]
      rwa [hh]
    · have he := labeledFace_map j e t htc
      cases ht
      exact he

/-- The sorted labels of a full geometric cell have a nondegenerate
barycentric determinant. -/
theorem regionOrdered_det_ne_zero {d : ℕ}
    (K : Geometry.SimplicialComplex ℝ (Fin d → ℝ)) (hfin : K.faces.Finite)
    (e : (Fin d → ℝ) ↪ V) (p : V → Fin (d+1) → ℝ)
    (hp : ∀ x, p (e x) = homBary d x)
    (w : Fin (d+1) → V) (hw : w ∈ regionOrderedCells K hfin (d+1) e) :
    (BaryMatrix p w).det ≠ 0 := by
  obtain ⟨s,hs,hcard,rfl⟩ := (mem_regionOrderedCells K hfin _ e _).mp hw
  let w := labeledFace e s hcard
  let q (j : Fin (d+1)) := Function.invFun e (w j)
  have he (j) : e (q j) = w j := by
    apply Function.invFun_eq
    have hh : w j ∈ e '' (s : Set _) := range_labeledFace e s hcard ▸ mem_range_self j
    exact image_subset_range _ _ hh
  have hq (j) : q j ∈ s := by
    have hh : w j ∈ e '' (s : Set _) := range_labeledFace e s hcard ▸ mem_range_self j
    obtain ⟨y,hy,hyw⟩ := hh
    exact e.injective (hyw.trans (he j).symm) ▸ hy
  let b : Fin (d+1) ↪ s :=
    ⟨fun i => ⟨q i,hq i⟩,fun i j h => (orderedFace_strictMono _ _).injective
      (by change w i = w j; rw [← he i,← he j]; exact congrArg e (congrArg Subtype.val h))⟩
  have hqind : AffineIndependent ℝ q := (K.indep hs).comp_embedding b
  have hm : BaryMatrix p w = BaryMatrix (homBary d) q := by
    ext i j
    change p (w j) i = homBary d (q j) i
    rw [← he j,hp]
  change (BaryMatrix p w).det ≠ 0
  rw [hm]
  exact baryMatrix_nonzero_of_affineIndependent q hqind

end KiwiLean.Wave4_5

namespace KiwiLean.Wave4_5
open Set

variable {V : Type*} [LinearOrder V]

noncomputable def traceLabelEmbedding {d : ℕ} (e : (Fin (d+1) → ℝ) ↪ V) :
    (Fin d → ℝ) ↪ V :=
  (⟨firstFacetChart d,firstFacetChart_injective d⟩ :
    (Fin d → ℝ) ↪ (Fin (d+1) → ℝ)).trans e

/-- Every ordered boundary cell is an actual facet of a full original cell. -/
theorem ordered_boundary_has_incidence {d : ℕ}
    (K : Geometry.SimplicialComplex ℝ (Fin (d+1) → ℝ)) (hfin : K.faces.Finite)
    (hK : K.space = homRegion (d+1)) (e : (Fin (d+1) → ℝ) ↪ V)
    (a : Fin (d+1) → V)
    (ha : a ∈ regionOrderedCells
      (affineTrace K (firstFacetChart d).toAffineMap (firstFacetChart_injective d))
      (affineTrace_finite K (firstFacetChart d).toAffineMap (firstFacetChart_injective d) hfin)
      (d+1) (traceLabelEmbedding e)) :
    ∃ w ∈ regionOrderedCells K hfin (d+2) e, ∃ j, Facet w j = a := by
  classical
  let j : (Fin d → ℝ) ↪ (Fin (d+1) → ℝ) := ⟨firstFacetChart d,firstFacetChart_injective d⟩
  let L := affineTrace K (firstFacetChart d).toAffineMap (firstFacetChart_injective d)
  let hL := affineTrace_finite K (firstFacetChart d).toAffineMap (firstFacetChart_injective d) hfin
  obtain ⟨s,hs,hc,rfl⟩ := (mem_regionOrderedCells L hL (d+1) (j.trans e) a).mp ha
  have hm : s.map j ∈ K.faces := by
    unfold L affineTrace at hs
    have hh : @Finset.image _ _ (Classical.decEq _) j s = s.map j := by
      let : DecidableEq (Fin (d+1) → ℝ) := Classical.decEq _
      exact (Finset.map_eq_image _ _).symm
    change @Finset.image _ _ (Classical.decEq _) j s ∈ K.faces at hs
    exact hh ▸ hs
  obtain ⟨t,ht,htc,hst⟩ := every_face_in_top K hfin (hK.symm ▸ homRegion_convex _)
    (hK.symm ▸ homRegion_nonempty_interior _) hm
  have hd : t.card=d+2 := by simpa using htc
  have hsc : (s.map j).card=d+1 := by simpa using hc
  obtain ⟨i,hi,_⟩ := labeledFace_is_facet e hsc hd hst
  refine ⟨labeledFace e t hd,(mem_regionOrderedCells K hfin _ e _).mpr ⟨t,ht,hd,rfl⟩,i,?_⟩
  rw [hi]
  exact (labeledFace_map j e s hc).symm

/-- The signed local facet ledger follows from a genuine geometric
simplicial subdivision in the homogeneous coordinate chart. -/
theorem region_local_facet_incidence {d : ℕ}
    (K : Geometry.SimplicialComplex ℝ (Fin (d+1) → ℝ)) (hfin : K.faces.Finite)
    (hK : K.space = homRegion (d+1)) (e : (Fin (d+1) → ℝ) ↪ V)
    (p : V → Fin (d+2) → ℝ) (hp : ∀ x, p (e x) = homBary (d+1) x)
    (a : Fin (d+1) → V) (ha : ¬ offFace p a) :
    LocalFacetIncidence (regionOrderedCells K hfin (d+2) e) p
      (regionOrderedCells
        (affineTrace K (firstFacetChart d).toAffineMap (firstFacetChart_injective d))
        (affineTrace_finite K (firstFacetChart d).toAffineMap (firstFacetChart_injective d) hfin)
        (d+1) (traceLabelEmbedding e)) a := by
  classical
  let W := regionOrderedCells K hfin (d+2) e
  let T := regionOrderedCells
      (affineTrace K (firstFacetChart d).toAffineMap (firstFacetChart_injective d))
      (affineTrace_finite K (firstFacetChart d).toAffineMap (firstFacetChart_injective d) hfin)
      (d+1) (traceLabelEmbedding e)
  let I := facetIncidences (orientedChain W p) a
  change LocalFacetIncidence W p T a
  apply localFacetIncidence_of_side_counts
  dsimp only
  by_cases hn : I.Nonempty
  · obtain ⟨⟨w,j⟩,hwj⟩ := hn
    obtain ⟨hw,hwa⟩ := (mem_oriented_facetIncidences W p a w j).mp hwj
    obtain ⟨t₀,ht₀,htd,hwt⟩ := (mem_regionOrderedCells K hfin _ e _).mp hw
    have hwa' : Facet (labeledFace e t₀ htd) j = a := by rw [hwt]; exact hwa
    obtain ⟨v,hv,hsd,hvlabel,hfa⟩ := facet_labeledFace_exists_erase e htd j
    let s := t₀.erase v
    have hst : s ⊆ t₀ := Finset.erase_subset _ _
    have hsa : labeledFace e s hsd = a := hfa.symm.trans hwa'
    clear hwa hwa'
    subst a
    let a := labeledFace e s hsd
    have hS : s ∈ K.faces := K.down_closed ht₀ hst (Finset.card_pos.mp (by change 0 < (t₀.erase v).card; rw [hsd]; omega))
    have htI : a ∈ T ↔ ∀ u ∈ s, homBary (d+1) u 0 = 0 := by
      exact mem_ordered_trace_iff K hfin e hS hsd
    have haR : range a = e '' (s : Set _) := range_labeledFace e s hsd
    let f := (facetHeight p a).toAffineMap.comp (homBary (d+1))
    have hf (u) (hu : u ∈ s) : f u = 0 := by
      obtain ⟨i,hi⟩ := show e u ∈ range a by rw [haR]; exact ⟨u,hu,rfl⟩
      change facetHeight p a (homBary (d+1) u) = 0
      rw [← hp, ← hi]
      exact facetHeight_zero_on_facet p a i
    let F (z : (Fin (d+2) → V) × Fin (d+2)) := (BaryMatrix p (coned z.1 z.2)).det
    have hF {u} {w' : Fin (d+2) → V} {j' : Fin (d+2)}
        (hw' : Facet w' j' = a) (hu : e u = w' j') : f u = F (w',j') := by
      change facetHeight p a (homBary (d+1) u) = _
      rw [← hp,hu,← hw',facetHeight_coned]
    have hnF (z : I) : F z ≠ 0 := by
      have hh := (mem_oriented_facetIncidences W p a z.val.1 z.val.2).mp z.property
      change (BaryMatrix p (coned z.val.1 z.val.2)).det ≠ 0
      rw [coned_det]
      exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (regionOrdered_det_ne_zero K hfin e p hp _ hh.1)
    have hvf : f v ≠ 0 := by
      have := hnF ⟨(w,j),hwj⟩
      have hwa'' : Facet w j = a := by rw [← hwt]; exact hfa
      rwa [← hF hwa'' (hvlabel.trans (congrFun hwt j))] at this
    have hother (i : Fin (d+1)) : ∃ v ∈ s, 0 < homBary (d+1) v i.succ := by
      by_contra! h
      apply ha
      refine ⟨i,?_⟩
      intro k
      obtain ⟨u,hus,heu⟩ := show a k ∈ e '' (s : Set _) by rw [← haR]; exact mem_range_self k
      change p (a k) i.succ = 0
      rw [← heu,hp]
      have huG : u ∈ homRegion (d+1) := hK ▸ K.subset_space hS hus
      exact le_antisymm (h u hus) (huG i.succ)
    let C := regionCells K hfin (d+2)
    let hC (t : Finset (Fin (d+1) → ℝ)) (ht : t ∈ C) := ((mem_regionCells K hfin _ t).mp ht).2
    let X := {t : Finset (Fin (d+1) → ℝ) // t ∈ C ∧ s ⊆ t}
    let Y := {t : Finset (Fin (d+1) → ℝ) // t ∈ K.faces ∧
        t.card = Module.finrank ℝ (Fin (d+1) → ℝ) + 1}
    have hd : Module.finrank ℝ (Fin (d+1) → ℝ) + 1=d+2 := by simp
    let E₁ : X ≃ I := orderedIncidenceEquiv e C hC s hsd p
    have hE (t : X) :
        ∃ v ∈ t.val, t.val.erase v = s ∧ e v = (E₁ t).val.1 (E₁ t).val.2 := by
      exact orderedIncidenceEquiv_missing e C hC s hsd p t
    let toY (t : X) : Y := ⟨t.val,((mem_regionCells K hfin _ _).mp t.2.1).1, hd.symm ▸ hC _ t.2.1⟩
    let fromY (t : Y) (hs : s ⊆ t.val) : X :=
      ⟨t.val,(mem_regionCells K hfin _ _).mpr ⟨t.2.1,hd ▸ t.2.2⟩,hs⟩
    have hside (R : ℝ → Prop) (hR : ¬ R 0)
        (h : ∃! t : Y, s ⊆ t.val ∧ ∃ v ∈ t.val, R (f v)) :
        ∃! i : I, R (F i) := by
      have hlink (t : X) : R (F (E₁ t)) ↔ ∃ u ∈ t.val, R (f u) := by
        obtain ⟨u,hu,hus,he⟩ := hE t
        have hface := (mem_oriented_facetIncidences W p a (E₁ t).val.1 (E₁ t).val.2).mp
          (E₁ t).property
        rw [← hF hface.2 he]
        constructor
        · intro hh
          exact ⟨u,hu,hh⟩
        · rintro ⟨v,hv,hvR⟩
          by_cases heq : v=u
          · exact heq ▸ hvR
          · have hvs : v ∈ s := hus ▸ Finset.mem_erase.mpr ⟨heq,hv⟩
            exact (hR (hf v hvs ▸ hvR)).elim
      obtain ⟨t,⟨ht,hR'⟩,hu⟩ := h
      refine ⟨E₁ (fromY t ht), (hlink _).mpr hR',?_⟩
      intro i hi
      let u := E₁.symm i
      have hui : E₁ u = i := E₁.apply_symm_apply i
      have hRu : ∃ v ∈ u.val, R (f v) := (hlink u).mp (hui.symm ▸ hi)
      have hh := hu (toY u) ⟨u.2.2,hRu⟩
      rw [← hui]
      exact congrArg E₁ (Subtype.ext (congrArg (fun t : Y => t.val) hh))
    rcases geometric_facet_sign_cases K hfin hK hst ht₀ htd hsd f hf hvf hother with
      ⟨⟨u,hu,hp'⟩,hpos,hneg⟩ | ⟨hz,hu,hpos⟩
    · right; left
      exact ⟨fun h => hp'.ne' ((htI.mp h) u hu),hside (0 < ·) (by simp) hpos,
        hside (· < 0) (by simp) hneg,hnF⟩
    · right; right
      refine ⟨htI.mpr hz,?_,?_,?_⟩
      · obtain ⟨t,ht,hu⟩ := hu
        refine ⟨E₁ (fromY t ht),trivial,?_⟩
        intro i _
        let u := E₁.symm i
        have hh := hu (toY u) u.2.2
        rw [← E₁.apply_symm_apply i]
        exact congrArg E₁ (Subtype.ext (congrArg (fun t : Y => t.val) hh))
      · intro i
        let u := E₁.symm i
        have hui : E₁ u = i := E₁.apply_symm_apply i
        obtain ⟨v,hv,he,hvl⟩ := hE u
        obtain ⟨v',hv',hvp⟩ := hpos (toY u) u.2.2
        have hh : v'=v := by
          by_contra hne
          exact hvp.ne' (hz _ (he ▸ Finset.mem_erase.mpr ⟨hne,hv'⟩))
        subst v'
        rw [hui] at hvl
        rw [← hvl,hp]
        exact hvp
      · intro i
        obtain ⟨v,hvs,hvl⟩ := show a i ∈ e '' (s : Set _) by rw [← haR]; exact mem_range_self i
        change p (a i) 0 = 0
        rw [← hvl,hp]
        exact hz v hvs
  · left
    refine ⟨Finset.not_nonempty_iff_eq_empty.mp hn,?_⟩
    intro ht
    obtain ⟨w,hw,j,hj⟩ := ordered_boundary_has_incidence K hfin hK e a ht
    exact hn ⟨(w,j),(mem_oriented_facetIncidences W p a w j).mpr ⟨hw,hj⟩⟩

end KiwiLean.Wave4_5

namespace KiwiLean.Wave4_5
open Set

variable {V : Type*} [LinearOrder V]

theorem ordered_boundary_labels_zero {d : ℕ}
    (K : Geometry.SimplicialComplex ℝ (Fin (d+1) → ℝ)) (hfin : K.faces.Finite)
    (e : (Fin (d+1) → ℝ) ↪ V)
    (p : V → Fin (d+2) → ℝ) (hp : ∀ x, p (e x) = homBary (d+1) x)
    (a : Fin (d+1) → V)
    (ha : a ∈ regionOrderedCells
      (affineTrace K (firstFacetChart d).toAffineMap (firstFacetChart_injective d))
      (affineTrace_finite K (firstFacetChart d).toAffineMap (firstFacetChart_injective d) hfin)
      (d+1) (traceLabelEmbedding e)) (i : Fin (d+1)) :
    p (a i) 0 = 0 := by
  let L := affineTrace K (firstFacetChart d).toAffineMap (firstFacetChart_injective d)
  let hL := affineTrace_finite K (firstFacetChart d).toAffineMap (firstFacetChart_injective d) hfin
  obtain ⟨s,hs,hc,rfl⟩ := (mem_regionOrderedCells L hL (d+1) (traceLabelEmbedding e) a).mp ha
  have hh : labeledFace (traceLabelEmbedding e) s hc i ∈ (traceLabelEmbedding e) '' (s : Set _) :=
    range_labeledFace (traceLabelEmbedding e) s hc ▸ mem_range_self i
  obtain ⟨x,_,hx⟩ := hh
  rw [← hx]
  change p (e (firstFacetChart d x)) 0 = 0
  rw [hp,firstFacetChart_bary_zero]

/-- Every finite geometric subdivision of the standard simplex supplies
the recursive signed facet ledger used in the Sperner proof. -/
theorem geometric_facet_ledger (d : ℕ)
    (K : Geometry.SimplicialComplex ℝ (Fin d → ℝ)) (hfin : K.faces.Finite)
    (hK : K.space = homRegion d) (e : (Fin d → ℝ) ↪ V)
    (p : V → Fin (d+1) → ℝ) (hp : ∀ x, p (e x) = homBary d x) :
    FacetLedger d (orientedChain (regionOrderedCells K hfin (d+1) e) p) p := by
  classical
  induction d with
  | zero =>
    apply FacetLedger.zero
    let w : Fin 1 → V := fun _ => e 0
    have hmem : (0 : Fin 0 → ℝ) ∈ K.space := by
      rw [hK]
      intro i
      have hi : i = Fin.last 0 := by apply Fin.ext; omega
      rw [hi,homBary_last]
      simp
    obtain ⟨s,hs,hc,_⟩ := geometric_top_cell_cover K hfin
      (hK.symm ▸ homRegion_convex 0) (hK.symm ▸ homRegion_nonempty_interior 0) hmem
    have hc' : s.card=1 := by simpa using hc
    have he (s : Finset (Fin 0 → ℝ)) (h : s.card=1) :
        labeledFace e s h = w := by
      funext i
      have hh : labeledFace e s h i ∈ e '' (s : Set _) := range_labeledFace e s h ▸ mem_range_self i
      obtain ⟨x,_,hx⟩ := hh
      rw [← hx,show x = 0 by exact Subsingleton.elim _ _]
    have hW : regionOrderedCells K hfin 1 e = {w} := by
      ext a
      rw [mem_regionOrderedCells,Finset.mem_singleton]
      constructor
      · rintro ⟨t,_,ht,rfl⟩
        exact he t ht
      · rintro rfl
        exact ⟨s,hs,hc',he s hc'⟩
    have hp0 : p (e 0) 0 = 1 := by
      rw [hp,show (0:Fin 1) = Fin.last 0 by exact Subsingleton.elim _ _,homBary_last]
      simp
    have hh : p (e ![]) 0 = 1 := by rw [show (![] : Fin 0 → ℝ) = 0 by exact Subsingleton.elim _ _,hp0]
    simp [chainEval,hW,orientedChain,orientationWeight,BaryMatrix,w,hh]
  | succ d ih =>
    let L := affineTrace K (firstFacetChart d).toAffineMap (firstFacetChart_injective d)
    let hL := affineTrace_finite K (firstFacetChart d).toAffineMap (firstFacetChart_injective d) hfin
    have hLs : L.space = homRegion d := affineTrace_homRegion K hfin hK
    let f := traceLabelEmbedding e
    have hdown (x : Fin d → ℝ) : down p (f x) = homBary d x := by
      funext i
      change p (e (firstFacetChart d x)) i.succ = _
      rw [hp,firstFacetChart_bary_succ]
    have hChild := ih L hL hLs f (down p) hdown
    apply oriented_ledger_from_local_incidence (T := regionOrderedCells L hL (d+1) f)
    · intro v hv
      obtain ⟨a,ha,i,rfl⟩ := hv
      obtain ⟨w,hw,j,hj⟩ := ordered_boundary_has_incidence K hfin hK e a ha
      refine ⟨⟨w,hw,j.succAbove i,?_⟩,ordered_boundary_labels_zero K hfin e p hp a ha i⟩
      exact congrFun hj i
    · exact regionOrdered_det_ne_zero K hfin e p hp
    · exact fun a ha => region_local_facet_incidence K hfin hK e p hp a ha
    · exact hChild

end KiwiLean.Wave4_5
