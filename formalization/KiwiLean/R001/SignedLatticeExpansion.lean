import KiwiLean.R001.PrimitiveFacetList
import KiwiLean.Wave3_7Degree

/-! Inclusion-exclusion for the actual lattice counts, with every finite
sample taken inside a single rational hull containing the radial pieces. -/
namespace KiwiLean.R001
open KiwiLean.Wave3_7 Set Finset
noncomputable section

variable {J I : Type*} [Fintype J] [Fintype I]

omit [Fintype I] in
theorem rational_hull_ray_radius (a : I → (J → ℝ) →ₗ[ℝ] ℝ) (b : I → ℝ)
    (hP : IsRationalPolytope (inequalityBody a b)) (x : J → ℝ) (hx : x ≠ 0) :
    BddAbove (feasibleRadius (fun i ↦ a i x) b) := by
  obtain ⟨V,hV⟩ := hP
  obtain ⟨B,hB⟩ := ((V.finite_toSet.image rationalPoint).isCompact_convexHull ℝ).isBounded.exists_norm_le
  refine ⟨B/‖x‖,?_⟩
  intro t ht
  change 0 ≤ t ∧ ∀ i, a i x*t ≤ b i at ht
  have hh : t • x ∈ inequalityBody a b := by
    intro i
    simpa [map_smul,smul_eq_mul,mul_comm] using ht.2 i
  have h := hB _ (hV ▸ hh)
  rw [norm_smul,Real.norm_of_nonneg ht.1] at h
  exact (le_div_iff₀ (norm_pos_iff.mpr hx)).mpr h

/-- Adding the origin to the vertex hull gives a common lattice sample
containing the body and every closed or half-open radial piece. -/
theorem signed_lattice_expansion (a : I → (J → ℝ) →ₗ[ℝ] ℝ) (b : I → ℝ)
    (hP : IsRationalPolytope (inequalityBody a b))
    (hne : (inequalityBody a b).Nonempty) (hout : ∃ i, b i < 0)
    (hFaces : ∀ i, (supportFace a b i).Nonempty)
    (k : ℕ) (hk : 0 < k) :
    let Spos := (Finset.univ : Finset I).filter fun i ↦ 0 < b i
    let Sneg := (Finset.univ : Finset I).filter fun i ↦ b i < 0
    ((dilatedLattice k (inequalityBody a b)).ncard:ℤ) =
      (∑ t : Spos.powerset.filter (·.Nonempty), (-1:ℤ)^(t.val.card+1) *
        ((dilatedLattice k (radialPiece (⋂ i ∈ t.val, supportFace a b i) (Icc 0 1))).ncard:ℤ)) -
      (∑ t : Sneg.powerset.filter (·.Nonempty), (-1:ℤ)^(t.val.card+1) *
        ((dilatedLattice k (radialPiece (⋂ i ∈ t.val, supportFace a b i) (Ico 0 1))).ncard:ℤ)) := by
  classical
  dsimp only
  let Spos := (Finset.univ : Finset I).filter fun i ↦ 0 < b i
  let Sneg := (Finset.univ : Finset I).filter fun i ↦ b i < 0
  set P := inequalityBody a b
  have hbdd := rational_hull_ray_radius a b hP
  obtain ⟨V,hV⟩ := hP
  let C := convexHull ℝ (rationalPoint '' ((insert 0 V : Finset (J → ℚ)) : Set (J → ℚ)))
  have hC : IsRationalPolytope C := ⟨insert 0 V,rfl⟩
  have hPC : P ⊆ C := by
    rw [hV]
    exact convexHull_mono (image_mono (by intro x hx; exact mem_insert_of_mem hx))
  have hz : (0 : J → ℝ) ∈ C := by
    apply subset_convexHull ℝ _
    exact ⟨0,mem_insert_self _ _,by ext j; simp [rationalPoint]⟩
  have hconv : Convex ℝ C := convex_convexHull ℝ _
  let x (z : J → ℤ) := (k:ℝ)⁻¹ • castPoint z
  let sf := rational_dilatedLattice_finite C hC k hk
  let sample := sf.toFinset
  have hcard (X : Set (J → ℝ)) (hX : X ⊆ C) :
      (sample.filter fun z ↦ x z ∈ X).card = (dilatedLattice k X).ncard := by
    have he : ((sample.filter fun z ↦ x z ∈ X : Finset (J → ℤ)) : Set (J → ℤ)) =
        dilatedLattice k X := by
      ext z
      simp only [Finset.mem_coe,mem_filter,sample,Set.Finite.mem_toFinset]
      change (x z ∈ C ∧ x z ∈ X) ↔ x z ∈ X
      exact ⟨fun h ↦ h.2,fun h ↦ ⟨hX h,h⟩⟩
    rw [← he,Set.ncard_coe_finset]
  have hpiece (F : Set (J → ℝ)) (T : Set ℝ)
      (hFC : F ⊆ C) (hT : T ⊆ Icc (0:ℝ) 1) : radialPiece F T ⊆ C := by
    intro w hw
    rcases hw with he | ⟨t,ht,_,v,hv,rfl⟩
    · exact he.symm ▸ hz
    · have hU := hT ht
      have hh := hconv hz (hFC hv) (sub_nonneg.mpr hU.2) hU.1 (sub_add_cancel _ _)
      simpa only [smul_zero,zero_add] using hh
  have hpyramid (i : I) (T : Set ℝ) (h0 : (0:ℝ) ∈ T)
      (hT : ∀ t ∈ T, (0:ℝ) ≤ t) (w : J → ℝ) :
      w ∈ radialPiece (supportFace a b i) T ↔
        ∃ v ∈ inequalityBody a b, a i v = b i ∧ ∃ t ∈ T, t • v = w := by
    constructor
    · rintro (he | ⟨t,ht,_,v,hv,he⟩)
      · obtain ⟨v,hv⟩ := hFaces i
        exact ⟨v,hv.1,hv.2,0,h0,(zero_smul _ _).trans he.symm⟩
      · exact ⟨v,hv.1,hv.2,t,ht,he⟩
    · rintro ⟨v,hv,he,t,ht,rfl⟩
      by_cases ht0 : t = 0
      · left
        simp [ht0]
      · exact Or.inr ⟨t,ht,lt_of_le_of_ne (hT t ht) (Ne.symm ht0),v,⟨hv,he⟩,rfl⟩
  have hposBi :
      Spos.biUnion (fun i ↦ radialSample sample x (supportFace a b i) (Icc 0 1)) =
        sample.filter (fun z ↦ x z ∈ hiddenPyramids a b) := by
    ext z
    constructor
    · intro hz'
      obtain ⟨i,hi,hz'⟩ := mem_biUnion.mp hz'
      have hi' := (mem_filter.mp hi).2
      have hh := mem_filter.mp (show z ∈ sample.filter _ from hz')
      obtain ⟨v,hv,he,t,ht,hw⟩ := (hpyramid i (Icc 0 1) (by simp) (fun _ h ↦ h.1) _).mp hh.2
      exact mem_filter.mpr ⟨hh.1,i,hi',v,hv,he,t,ht,hw⟩
    · intro hz'
      obtain ⟨hzS,i,hi,v,hv,hvI,t,ht,he⟩ := mem_filter.mp hz'
      refine mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,?_⟩
      exact mem_filter.mpr ⟨hzS,(hpyramid i (Icc 0 1) (by simp) (fun _ h ↦ h.1) _).mpr
        ⟨v,hv,hvI,t,ht,he⟩⟩
  have hnegBi :
      Sneg.biUnion (fun i ↦ radialSample sample x (supportFace a b i) (Ico 0 1)) =
        sample.filter (fun z ↦ x z ∈ visiblePyramids a b) := by
    ext z
    constructor
    · intro hz'
      obtain ⟨i,hi,hz'⟩ := mem_biUnion.mp hz'
      have hi' := (mem_filter.mp hi).2
      have hh := mem_filter.mp (show z ∈ sample.filter _ from hz')
      obtain ⟨v,hv,he,t,ht,hw⟩ := (hpyramid i (Ico 0 1) (by norm_num) (fun _ h ↦ h.1) _).mp hh.2
      exact mem_filter.mpr ⟨hh.1,i,hi',v,hv,he,t,ht,hw⟩
    · intro hz'
      obtain ⟨hzS,i,hi,v,hv,hvI,t,ht,he⟩ := mem_filter.mp hz'
      refine mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,?_⟩
      exact mem_filter.mpr ⟨hzS,(hpyramid i (Ico 0 1) (by norm_num) (fun _ h ↦ h.1) _).mpr
        ⟨v,hv,hvI,t,ht,he⟩⟩
  have H := signed_radial_count sample x a b hne hout hbdd
  rw [hcard P hPC,← hposBi,← hnegBi] at H
  have HP : ∀ i ∈ Spos, ∀ j ∈ Spos, (0 < b i ∧ 0 < b j) ∨ (b i < 0 ∧ b j < 0) :=
    fun i hi j hj ↦ Or.inl ⟨(mem_filter.mp hi).2,(mem_filter.mp hj).2⟩
  have HN : ∀ i ∈ Sneg, ∀ j ∈ Sneg, (0 < b i ∧ 0 < b j) ∨ (b i < 0 ∧ b j < 0) :=
    fun i hi j hj ↦ Or.inr ⟨(mem_filter.mp hi).2,(mem_filter.mp hj).2⟩
  have hCount (S : Finset I) (T : Set ℝ) (hT : T ⊆ Icc (0:ℝ) 1)
      (hS : ∀ i ∈ S, ∀ j ∈ S, (0 < b i ∧ 0 < b j) ∨ (b i < 0 ∧ b j < 0)) :
      ((S.biUnion (fun i ↦ radialSample sample x (supportFace a b i) T)).card:ℤ) =
      ∑ t : S.powerset.filter (·.Nonempty), (-1:ℤ)^(t.val.card+1) *
        ((dilatedLattice k (radialPiece (⋂ i ∈ t.val, supportFace a b i) T)).ncard:ℤ) := by
    rw [radial_count_inclusion_exclusion sample x a b S T hS]
    apply sum_congr rfl
    intro t _
    obtain ⟨i,hi⟩ := (mem_filter.mp t.property).2
    have hh : (⋂ j ∈ t.val, supportFace a b j) ⊆ C := by
      intro y hy
      simp only [mem_iInter] at hy
      exact hPC ((hy i hi).1)
    rw [radialSample,hcard _ (hpiece _ _ hh hT)]
  have HP' := hCount Spos (Icc 0 1) Subset.rfl HP
  have HN' := hCount Sneg (Ico 0 1) (fun _ h ↦ ⟨h.1,h.2.le⟩) HN
  change _ = _ - _
  rw [← HP',← HN']
  exact eq_sub_of_add_eq (by exact_mod_cast H)

#print axioms signed_lattice_expansion
end
end KiwiLean.R001
