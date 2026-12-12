module

public import KiwiLean.SpeyerP2bcSupport.P2bRelativeChambers
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open Set Topology
open scoped Topology
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
theorem affineSpan_eq_of_relative_open (A : AffineSubspace ℝ V) (U : Set V)
    (hu : U⊆A) (hne : U.Nonempty) (hop : IsOpen ((↑) ⁻¹' U : Set A)) :
    affineSpan ℝ U=A := by
  obtain ⟨x,hx⟩ := hne
  let inst : Nonempty A := ⟨⟨x,hu hx⟩⟩
  let W : Set A := (↑) ⁻¹' U
  have H := hop.affineSpan_eq_top (show W.Nonempty from ⟨⟨x,hu hx⟩,hx⟩)
  have he : A.subtype '' W=U := by
    ext z
    constructor
    · rintro ⟨y,hy,rfl⟩; exact hy
    · intro hz; exact ⟨⟨z,hu hz⟩,hz,rfl⟩
  rw [←he,←AffineSubspace.map_span,H]
  ext z
  constructor
  · rintro ⟨y,_,rfl⟩; exact y.property
  · intro hz; exact ⟨⟨z,hz⟩,AffineSubspace.mem_top _ _ _,rfl⟩

theorem affineSpan_closure_eq (U : Set V) : affineSpan ℝ (closure U)=affineSpan ℝ U :=
  le_antisymm (affineSpan_le.mpr (closure_minimal (subset_affineSpan ℝ U)
    (affineSpan ℝ U).closed_of_finiteDimensional)) (affineSpan_mono ℝ subset_closure)

omit [FiniteDimensional ℝ V] in
theorem relative_open_intrinsic_preimage (S : Set V) (A : AffineSubspace ℝ V)
    (hA : A ≤ affineSpan ℝ S) : IsOpen ((↑) ⁻¹' intrinsicInterior ℝ S : Set A) := by
  let f (z : A) : affineSpan ℝ S := ⟨z.val,hA z.property⟩
  have c : Continuous f := continuous_subtype_val.subtype_mk _
  have E : (((↑) : A→V) ⁻¹' intrinsicInterior ℝ S) =
      f ⁻¹' (interior (Subtype.val ⁻¹' S)) := by
    ext z
    rw [mem_preimage,mem_intrinsicInterior,mem_preimage]
    constructor
    · rintro ⟨v,hv,eq⟩
      have ev : v=f z := Subtype.ext eq
      exact ev ▸ hv
    · intro h
      exact ⟨f z,h,rfl⟩
  rw [E]
  exact isOpen_interior.preimage c

theorem affineSpan_closure_side (S : Set V) (L : V→L[ℝ]ℝ) (c : ℝ) (s : CutSign)
    (h : s≠.zero) (hne : (intrinsicInterior ℝ S ∩ s.strict L c).Nonempty) :
    affineSpan ℝ (closure (intrinsicInterior ℝ S ∩ s.strict L c))=affineSpan ℝ S := by
  rw [affineSpan_closure_eq]
  apply affineSpan_eq_of_relative_open _ _ (fun _ hx=>subset_affineSpan ℝ S (intrinsicInterior_subset hx.1)) hne
  rw [preimage_inter]
  apply (relative_open_intrinsic_preimage S _ le_rfl).inter
  apply IsOpen.preimage continuous_subtype_val
  cases s
  · exact isOpen_lt L.continuous continuous_const
  · exact (h rfl).elim
  · exact isOpen_lt continuous_const L.continuous

theorem affineSpan_closure_center (S : Set V) (L : V→L[ℝ]ℝ) (c : ℝ)
    {z : V} (hz : z∈intrinsicInterior ℝ S) (hz0 : L z=c) :
    affineSpan ℝ (closure (intrinsicInterior ℝ S ∩ CutSign.zero.strict L c)) =
      affineSpan ℝ S ⊓ AffineSubspace.mk' z (LinearMap.ker L.toLinearMap) := by
  let A := affineSpan ℝ S
  let K := AffineSubspace.mk' z (LinearMap.ker L.toLinearMap)
  have he (v : V) : v∈K ↔ L v=c := by
    change v -ᵥ z ∈ LinearMap.ker L.toLinearMap ↔ _
    change v-z ∈ LinearMap.ker L.toLinearMap ↔ _
    rw [LinearMap.mem_ker,ContinuousLinearMap.coe_coe,map_sub,hz0,sub_eq_zero]
  let W := intrinsicInterior ℝ S ∩ CutSign.zero.strict L c
  have H : W⊆A⊓K := by
    rintro v ⟨hv,h0⟩
    exact ⟨subset_affineSpan ℝ _ (intrinsicInterior_subset hv),(he _).mpr h0⟩
  have ht : (A⊓K : AffineSubspace ℝ V) ≤ A := inf_le_left
  have U : ((↑) ⁻¹' W : Set (A⊓K : AffineSubspace ℝ V)) =
      ((↑) ⁻¹' intrinsicInterior ℝ S : Set (A⊓K : AffineSubspace ℝ V)) := by
    ext x
    exact ⟨fun h=>h.1,fun h=>⟨h,(he _).mp x.property.2⟩⟩
  rw [affineSpan_closure_eq]
  exact affineSpan_eq_of_relative_open _ _ H ⟨z,hz,hz0⟩
    (U ▸ relative_open_intrinsic_preimage S _ ht)

theorem affineDim_closure_center (S : Set V) (L : V→L[ℝ]ℝ) (c : ℝ)
    {z a : V} (hz : z∈intrinsicInterior ℝ S) (hz0 : L z=c)
    (ha : a∈intrinsicInterior ℝ S) (ha0 : L a≠c) :
    Module.finrank ℝ (affineSpan ℝ (closure (intrinsicInterior ℝ S ∩ CutSign.zero.strict L c))).direction + 1 =
      Module.finrank ℝ (affineSpan ℝ S).direction := by
  let A := affineSpan ℝ S
  have hzA : z∈A := subset_affineSpan ℝ _ (intrinsicInterior_subset hz)
  have haA : a∈A := subset_affineSpan ℝ _ (intrinsicInterior_subset ha)
  have hzK : z∈AffineSubspace.mk' z (LinearMap.ker L.toLinearMap) := by simp
  rw [affineSpan_closure_center S L c hz hz0,AffineSubspace.direction_inf_of_mem hzA hzK,
    AffineSubspace.direction_mk']
  let f := L.toLinearMap.comp A.direction.subtype
  have H : f≠0 := by
    intro he
    have H := congrFun (congrArg (fun w : A.direction→ₗ[ℝ]ℝ=>⇑w) he)
      ⟨a-ᵥz,AffineSubspace.vsub_mem_direction haA hzA⟩
    change L (a-z)=0 at H
    exact ha0 (sub_eq_zero.mp (by simpa only [map_sub,hz0] using H))
  have J := Module.Dual.finrank_ker_add_one_of_ne_zero H
  have eq : Submodule.map A.direction.subtype (LinearMap.ker f) =
      A.direction ⊓ LinearMap.ker L.toLinearMap := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y.property,hy⟩
    · rintro ⟨hx,hL⟩
      exact ⟨⟨x,hx⟩,hL,rfl⟩
  rw [←eq,(Submodule.equivMapOfInjective A.direction.subtype (Submodule.subtype_injective _) (LinearMap.ker f)).finrank_eq.symm]
  exact J

theorem intrinsicInterior_closure_of_relatively_open_convex
    (A : AffineSubspace ℝ V) (W : Set V) (hW : Convex ℝ W) (he : W⊆A)
    (hne : W.Nonempty) (hop : IsOpen ((↑) ⁻¹' W : Set A)) :
    intrinsicInterior ℝ (closure W)=W := by
  obtain ⟨x,hx⟩ := hne
  let x' : A := ⟨x,he hx⟩
  let inst : Nonempty A := ⟨x'⟩
  let e := AffineIsometryEquiv.vaddConst ℝ x'
  let f : A.direction→ᵃ[ℝ] V := A.subtype.comp e.toAffineEquiv.toAffineMap
  have fe : ⇑f=(Subtype.val : A→V) ∘ e := rfl
  have embed : IsClosedEmbedding (f : A.direction→V) := by
    rw [fe]
    exact A.closed_of_finiteDimensional.isClosedEmbedding_subtypeVal.comp e.toHomeomorph.isClosedEmbedding
  let U := (f : A.direction→V) ⁻¹' W
  have hi : f '' U=W := by
    ext z
    constructor
    · rintro ⟨v,hv,rfl⟩; exact hv
    · intro hz
      exact ⟨e.symm ⟨z,he hz⟩,by simpa [U,fe] using hz,by simp [fe]⟩
  have openU : IsOpen U := by
    change IsOpen ((f : A.direction→V) ⁻¹' W)
    rw [fe,preimage_comp]
    exact hop.preimage e.continuous
  have hU : Convex ℝ U := hW.affine_preimage f
  have ni : (interior U).Nonempty := by
    rw [openU.interior_eq]
    exact ⟨0,by simpa [U,fe,e,x'] using hx⟩
  have eqU : (f : A.direction→V) ⁻¹' closure W=closure U := by
    rw [←hi,embed.closure_image_eq,preimage_image_eq _ embed.injective]
  have span : affineSpan ℝ (closure W)=A := by
    rw [affineSpan_closure_eq]
    exact affineSpan_eq_of_relative_open A W he ⟨x,hx⟩ hop
  unfold intrinsicInterior
  rw [span,←image_interior_preimage_comp e e.toHomeomorph.isHomeomorph]
  change f '' interior ((f : A.direction→V) ⁻¹' closure W)=_
  rw [eqU,hU.interior_closure_eq_interior_of_nonempty_interior ni,openU.interior_eq,hi]

omit [FiniteDimensional ℝ V] in
theorem intrinsicInterior_convex (S : Set V) (hs : Convex ℝ S) :
    Convex ℝ (intrinsicInterior ℝ S) := by
  by_cases hn : (intrinsicInterior ℝ S).Nonempty
  · obtain ⟨x,hx⟩ := hn
    let A := affineSpan ℝ S
    let x' : A := ⟨x,subset_affineSpan ℝ _ (intrinsicInterior_subset hx)⟩
    let inst : Nonempty A := ⟨x'⟩
    let e := AffineIsometryEquiv.vaddConst ℝ x'
    let f : A.direction→ᵃ[ℝ] V := A.subtype.comp e.toAffineEquiv.toAffineMap
    unfold intrinsicInterior
    rw [←image_interior_preimage_comp e e.toHomeomorph.isHomeomorph]
    change Convex ℝ (f '' interior ((f : A.direction→V) ⁻¹' S))
    exact (hs.affine_preimage f).interior.affine_image f
  · rw [Set.not_nonempty_iff_eq_empty.mp hn]
    exact convex_empty

omit [FiniteDimensional ℝ V] in
theorem CutSign.strict_convex (L : V→L[ℝ]ℝ) (c : ℝ) (s : CutSign) :
    Convex ℝ (s.strict L c) := by
  cases s
  · exact (convex_Iio c).linear_preimage L.toLinearMap
  · exact (convex_singleton c).linear_preimage L.toLinearMap
  · exact (convex_Ioi c).linear_preimage L.toLinearMap

theorem intrinsicInterior_closure_chamber (S : Set V) (hs : Convex ℝ S)
    (L : V→L[ℝ]ℝ) (c : ℝ) (s : CutSign)
    (hne : (intrinsicInterior ℝ S ∩ s.strict L c).Nonempty) :
    intrinsicInterior ℝ (closure (intrinsicInterior ℝ S ∩ s.strict L c)) =
      intrinsicInterior ℝ S ∩ s.strict L c := by
  let W := intrinsicInterior ℝ S ∩ s.strict L c
  have hw : Convex ℝ W := (intrinsicInterior_convex S hs).inter (s.strict_convex L c)
  cases s with
  | neg =>
    apply intrinsicInterior_closure_of_relatively_open_convex (affineSpan ℝ S) W hw
      (fun _ hx=>subset_affineSpan ℝ S (intrinsicInterior_subset hx.1)) hne
    rw [preimage_inter]
    exact (relative_open_intrinsic_preimage S _ le_rfl).inter
      ((isOpen_lt L.continuous continuous_const).preimage continuous_subtype_val)
  | pos =>
    apply intrinsicInterior_closure_of_relatively_open_convex (affineSpan ℝ S) W hw
      (fun _ hx=>subset_affineSpan ℝ S (intrinsicInterior_subset hx.1)) hne
    rw [preimage_inter]
    exact (relative_open_intrinsic_preimage S _ le_rfl).inter
      ((isOpen_lt continuous_const L.continuous).preimage continuous_subtype_val)
  | zero =>
    obtain ⟨z,hz,hz0⟩ := hne
    let K := AffineSubspace.mk' z (LinearMap.ker L.toLinearMap)
    let A := affineSpan ℝ S ⊓ K
    have he (v : V) : v∈K ↔ L v=c := by
      change v-z ∈ LinearMap.ker L.toLinearMap ↔ _
      rw [LinearMap.mem_ker,ContinuousLinearMap.coe_coe,map_sub,show L z=c from hz0,sub_eq_zero]
    apply intrinsicInterior_closure_of_relatively_open_convex A W hw
      (fun _ hx=>⟨subset_affineSpan ℝ S (intrinsicInterior_subset hx.1),(he _).mpr hx.2⟩) ⟨z,hz,hz0⟩
    have h : ((↑) ⁻¹' W : Set A) = ((↑) ⁻¹' intrinsicInterior ℝ S : Set A) := by
      ext x
      exact ⟨fun h=>h.1,fun h=>⟨h,(he _).mp x.property.2⟩⟩
    rw [h]
    exact relative_open_intrinsic_preimage S _ inf_le_left

#print axioms intrinsicInterior_closure_chamber
#print axioms intrinsicInterior_closure_of_relatively_open_convex
#print axioms affineDim_closure_center
#print axioms affineSpan_closure_side
end KiwiLean.Speyer.Structure.Penultimate
