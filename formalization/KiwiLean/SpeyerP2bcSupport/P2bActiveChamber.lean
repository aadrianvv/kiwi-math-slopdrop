module

public import KiwiLean.SpeyerP2bcSupport.P2bInteriorIdentity

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open Set
open scoped Topology BigOperators Classical
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {J : Type*} [Fintype J]

def activeLabels (cut : J→HyperCut V) (x : V) : Set J :=
  {i | ∀ j, (cut j).1 x-(cut j).2 ≤ (cut i).1 x-(cut i).2}

def closedActiveFace (P : Set V) (cut : J→HyperCut V) (A : Set J) : Set V :=
  {x∈P | A⊆activeLabels cut x}

def strictActiveFace (P : Set V) (cut : J→HyperCut V) (A : Set J) : Set V :=
  {x∈intrinsicInterior ℝ P | activeLabels cut x=A}

omit [FiniteDimensional ℝ V] [Fintype J] in
theorem activeFace_comparisons (cut : J→HyperCut V) {A : Set J} {a : J} (ha : a∈A)
    (x : V) :
    activeLabels cut x=A ↔
      (∀ j∈A, ((cut j).1-(cut a).1) x=(cut j).2-(cut a).2) ∧
      (∀ j∉A, ((cut j).1-(cut a).1) x<(cut j).2-(cut a).2) := by
  constructor
  · intro h
    have H := h.symm ▸ ha
    change ∀ j, _ at H
    constructor
    · intro j hj
      have K := h.symm ▸ hj
      change ∀ j', _ at K
      simp only [sub_apply]
      linarith [H j,K a]
    · intro j hj
      by_contra hn
      apply hj
      rw [←h]
      change ∀ k, _
      intro k
      simp only [sub_apply,not_lt] at hn
      linarith [H k]
  · rintro ⟨eq,lt⟩
    ext j
    constructor
    · intro h
      by_contra hn
      have T := lt j hn
      have H := h a
      simp only [sub_apply] at T
      linarith
    · intro h k
      have H := eq j h
      by_cases hk : k∈A
      · have K := eq k hk
        simp only [sub_apply] at H K
        linarith
      · have K := lt k hk
        simp only [sub_apply] at H K
        linarith

omit [Fintype J] in
theorem closure_strictActiveFace (P : Set V) (hP : Convex ℝ P) (cP : IsClosed P)
    (cut : J→HyperCut V) {A : Set J} (hA : A.Nonempty)
    (hne : (strictActiveFace P cut A).Nonempty) :
    closure (strictActiveFace P cut A)=closedActiveFace P cut A := by
  classical
  obtain ⟨a,ha⟩ := hA
  obtain ⟨u,hu,huA⟩ := hne
  let f (i j : J) : V→L[ℝ]ℝ := (cut j).1-(cut i).1
  let c (i j : J) := (cut j).2-(cut i).2
  have E : closedActiveFace P cut A=P∩⋂ i∈A, ⋂ j, {x | f i j x≤c i j} := by
    ext x
    simp only [closedActiveFace,activeLabels,f,c,sub_apply,subset_def,mem_ofPred_eq,mem_inter_iff,mem_iInter]
    constructor <;> rintro ⟨hf,hh⟩ <;> exact ⟨hf,fun i hi j=>by linarith [hh i hi j]⟩
  apply le_antisymm
  · apply closure_minimal
    · rintro x ⟨hx,h⟩
      exact ⟨intrinsicInterior_subset hx,h.symm ▸ subset_rfl⟩
    · rw [E]
      exact cP.inter (isClosed_iInter fun i=>isClosed_iInter fun _=>isClosed_iInter fun j=>
        isClosed_le (f i j).continuous continuous_const)
  · rintro v ⟨hv,hvA⟩
    have hv' : v∈intrinsicClosure ℝ P := by simpa [cP.closure_eq] using hv
    have hseg := hP.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior hu hv'
    have G : openSegment ℝ u v ⊆ strictActiveFace P cut A := by
      intro z hz
      refine ⟨hseg hz,(activeFace_comparisons cut ha z).mpr ?_⟩
      have ac := (activeFace_comparisons cut ha u).mp huA
      have H (j : J) : f a j v≤c a j := by
        have K := hvA ha j
        simp only [f,c,sub_apply]
        linarith
      refine ⟨?_,?_⟩
      · intro j hj
        have H' : c a j≤f a j v := by
          have K := hvA hj a
          simp only [f,c,sub_apply]
          linarith
        exact CutSign.zero.segment_strict_weak (f a j) (c a j) (ac.1 j hj) (le_antisymm (H j) H') hz
      · intro j hj
        exact CutSign.neg.segment_strict_weak (f a j) (c a j) (ac.2 j hj) (H j) hz
    exact (closure_mono G) (segment_subset_closure_openSegment (right_mem_segment ℝ u v))

theorem strictActiveFace_is_intrinsicInterior (P : Set V) (hP : Convex ℝ P) (cP : IsClosed P)
    (cut : J→HyperCut V) {A : Set J} (hA : A.Nonempty)
    (hne : (strictActiveFace P cut A).Nonempty) :
    intrinsicInterior ℝ (closedActiveFace P cut A)=strictActiveFace P cut A := by
  classical
  rw [←closure_strictActiveFace P hP cP cut hA hne]
  obtain ⟨a,ha⟩ := hA
  obtain ⟨z,hz,hzA⟩ := hne
  let f (j : J) : V→L[ℝ]ℝ := (cut j).1-(cut a).1
  let c (j : J) := (cut j).2-(cut a).2
  let K (j : J) := AffineSubspace.mk' z (LinearMap.ker (f j).toLinearMap)
  let S := affineSpan ℝ P ⊓ ⨅ j∈A, K j
  have hz0 (j : J) (hj : j∈A) : f j z=c j :=
    ((activeFace_comparisons cut ha z).mp hzA).1 j hj
  have he (j : J) (hj : j∈A) (v : V) : v∈K j ↔ f j v=c j := by
    change v-z ∈ LinearMap.ker (f j).toLinearMap ↔ _
    rw [LinearMap.mem_ker,ContinuousLinearMap.coe_coe,map_sub,hz0 j hj,sub_eq_zero]
  have sub : strictActiveFace P cut A ⊆ S := by
    rintro x ⟨hx,h⟩
    refine ⟨subset_affineSpan ℝ _ (intrinsicInterior_subset hx),?_⟩
    change x∈(⨅ j∈A, K j : AffineSubspace ℝ V)
    simp only [AffineSubspace.mem_iInf_iff]
    exact fun j hj=>(he j hj x).mpr (((activeFace_comparisons cut ha x).mp h).1 j hj)
  have ex : ((↑) ⁻¹' strictActiveFace P cut A : Set S) =
      ((↑) ⁻¹' intrinsicInterior ℝ P : Set S) ∩ ⋂ j, {x : S | j∉A → f j x<c j} := by
    ext x
    have H := x.property.2
    change (x : V) ∈ (⨅ j∈A, K j : AffineSubspace ℝ V) at H
    simp only [AffineSubspace.mem_iInf_iff] at H
    simp only [mem_preimage,mem_inter_iff,mem_iInter,mem_ofPred_eq,strictActiveFace]
    rw [activeFace_comparisons cut ha]
    have heq : ∀ j∈A, f j (x:V)=c j := fun j hj=>(he j hj x).mp (H j hj)
    tauto
  have hop : IsOpen ((↑) ⁻¹' strictActiveFace P cut A : Set S) := by
    rw [ex]
    exact (relative_open_intrinsic_preimage P _ inf_le_left).inter
      (isOpen_iInter_of_finite fun j=>by
        by_cases hj : j∈A
        · simp [hj]
        · simpa only [hj,not_false_eq_true,true_implies] using
            (show IsOpen {v : S | f j v<c j} from
              isOpen_lt ((f j).continuous.comp continuous_subtype_val) continuous_const))
  have C : Convex ℝ (strictActiveFace P cut A) := by
    have E : strictActiveFace P cut A = intrinsicInterior ℝ P ∩
        ((⋂ j∈A, {x | f j x=c j}) ∩ (⋂ j∉A, {x | f j x<c j})) := by
      ext x
      simp only [strictActiveFace,mem_ofPred_eq,mem_inter_iff,mem_iInter,activeFace_comparisons cut ha]
      rfl
    rw [E]
    exact (intrinsicInterior_convex P hP).inter
      ((convex_iInter fun j=>convex_iInter fun _=>CutSign.zero.strict_convex (f j) (c j)).inter
        (convex_iInter fun j=>convex_iInter fun _=>CutSign.neg.strict_convex (f j) (c j)))
  exact intrinsicInterior_closure_of_relatively_open_convex S _ C sub ⟨z,hz,hzA⟩ hop

noncomputable def activeComparisonList (cut : J→HyperCut V) : List (HyperCut V) :=
  (Finset.univ : Finset (J×J)).toList.map
    (fun ij=>((cut ij.2).1-(cut ij.1).1,(cut ij.2).2-(cut ij.1).2))

noncomputable def signedActiveLabels (P : Set V) (cut : J→HyperCut V) :=
  { A : Set J // (strictActiveFace P cut A).Nonempty }

theorem signed_active_face_identity [Nonempty J] (P : Set V) (hP : Convex ℝ P) (cP : IsClosed P)
    (cut : J→HyperCut V) (x : V)
    [Fintype (signedActiveLabels P cut)] :
    indicator P x= ∑ A : signedActiveLabels P cut,
      (-1:ℚ)^(polyDim P+polyDim (closedActiveFace P cut A.val))*indicator (closedActiveFace P cut A.val) x := by
  classical
  let L := activeComparisonList cut
  let Q (A : signedActiveLabels P cut) := closedActiveFace P cut A.val
  have act (y : V) : (activeLabels cut y).Nonempty := by
    obtain ⟨j,_,hj⟩ := Finset.exists_max_image (Finset.univ : Finset J)
      (fun i=>(cut i).1 y-(cut i).2) Finset.univ_nonempty
    exact ⟨j,fun i=>hj i (Finset.mem_univ _)⟩
  have ne (A : signedActiveLabels P cut) : A.val.Nonempty := by
    obtain ⟨y,_,hy⟩ := A.property
    exact hy ▸ act y
  have intEq (A : signedActiveLabels P cut) : intrinsicInterior ℝ (Q A)=strictActiveFace P cut A.val :=
    strictActiveFace_is_intrinsicInterior P hP cP cut (ne A) A.property
  have sub (A : signedActiveLabels P cut) : intrinsicInterior ℝ (Q A)⊆intrinsicInterior ℝ P := by
    rw [intEq]
    exact fun _ h=>h.1
  refine signed_indicator_of_chamber_partition L P Q hP cP ?_ ?_ sub ?_ ?_ x
  · intro A
    rw [show Q A=closure (strictActiveFace P cut A.val) from
      (closure_strictActiveFace P hP cP cut (ne A) A.property).symm]
    obtain ⟨a,ha⟩ := ne A
    let f (j : J) : V→L[ℝ]ℝ := (cut j).1-(cut a).1
    let c (j : J) := (cut j).2-(cut a).2
    have H : strictActiveFace P cut A.val = intrinsicInterior ℝ P ∩
        ((⋂ j∈A.val, {v | f j v=c j}) ∩ (⋂ j∉A.val, {v | f j v<c j})) := by
      ext v
      simp only [strictActiveFace,mem_ofPred_eq,mem_inter_iff,mem_iInter,activeFace_comparisons cut ha]
      rfl
    rw [H]
    exact ((intrinsicInterior_convex P hP).inter
      ((convex_iInter fun j=>convex_iInter fun _=>CutSign.zero.strict_convex (f j) (c j)).inter
        (convex_iInter fun j=>convex_iInter fun _=>CutSign.neg.strict_convex (f j) (c j)))).closure
  · intro A
    rw [show Q A=closure (strictActiveFace P cut A.val) from
      (closure_strictActiveFace P hP cP cut (ne A) A.property).symm]
    exact isClosed_closure
  · apply chamber_partition_cover_of_constant_membership L P Q sub
    · intro y hy
      exact ⟨⟨activeLabels cut y,⟨y,hy,rfl⟩⟩,(intEq _).symm ▸ ⟨hy,rfl⟩⟩
    · intro p A u v _ hv huP hvP hu
      rw [intEq] at hu ⊢
      refine ⟨hv,?_⟩
      have e : activeLabels cut u=activeLabels cut v := by
        ext i
        change (∀ j, _) ↔ (∀ j, _)
        have H (j : J) : ((cut j).1 u-(cut j).2≤(cut i).1 u-(cut i).2) ↔
            ((cut j).1 v-(cut j).2≤(cut i).1 v-(cut i).2) := by
          let k : HyperCut V := ((cut j).1-(cut i).1,(cut j).2-(cut i).2)
          have hk : k ∈ L := by
            change k ∈ (Finset.univ : Finset (J×J)).toList.map _
            exact List.mem_map.mpr ⟨(i,j),by simp,rfl⟩
          have hh := (pattern_same_comparison L p huP hvP k hk).1
          simp only [k,sub_apply] at hh
          constructor
          · intro h
            have he := hh.mp (by linarith)
            linarith
          · intro h
            have he := hh.mpr (by linarith)
            linarith
        exact forall_congr' H
      exact e.symm.trans hu.2
  · intro A B h
    rw [intEq,intEq]
    exact disjoint_left.mpr fun y hy hz=>h (Subtype.ext (hy.2.symm.trans hz.2))

#print axioms signed_active_face_identity
#print axioms strictActiveFace_is_intrinsicInterior
#print axioms closure_strictActiveFace
end KiwiLean.Speyer.Structure.Penultimate
