module

public import KiwiLean.SpeyerP2bcSupport.P2bChartAllowedRestriction

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Structure.Penultimate KiwiLean.Speyer.Structure Matroid Set
open scoped Classical

theorem chart_permitted_map {U V : Type*} [DecidableEq U] [DecidableEq V]
    (f : U ↪ V) (S : Finset U) (P : Finset U→Prop) (Q : Finset V→Prop)
    (h : ∀ X ⊆ S,P X ↔ Q (X.map f)) :
    (permitted S P).map (Finset.mapEmbedding f).toEmbedding = permitted (S.map f) Q := by
  ext Y
  constructor
  · intro hm
    obtain ⟨X,hX,rfl⟩ := Finset.mem_map.mp hm
    obtain ⟨hs,hp⟩ := (mem_permitted _ _ _).mp hX
    exact (mem_permitted _ _ _).mpr ⟨Finset.map_subset_map.mpr hs,(h X hs).mp hp⟩
  · intro hm
    obtain ⟨hs,hq⟩ := (mem_permitted _ _ _).mp hm
    let X := Y.preimage (f : U→V) f.injective.injOn
    have H : X.map f=Y := by
      ext y
      constructor
      · intro hh
        obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hh
        exact Finset.mem_preimage.mp hx
      · intro hh
        obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp (hs hh)
        exact Finset.mem_map.mpr ⟨i,Finset.mem_preimage.mpr hh,rfl⟩
    have hx : X⊆S := (Finset.map_subset_map (f:=f)).mp (H.symm ▸ hs)
    exact Finset.mem_map.mpr ⟨X,(mem_permitted _ _ _).mpr ⟨hx,(h X hx).mpr (H.symm ▸ hq)⟩,H⟩

theorem diagonalIndep_restrict_chart {E : Type*} [Finite E] {m : ℕ} (M : Matroid E)
    {A : Set E} (hA : A⊆M.E) (f : Fin m ↪ E) (hf : range f=A) (X : Set (Fin m)) :
    diagonalDilworthIndep ((M ↾ A).comap f) X ↔ diagonalDilworthIndep M (f '' X) := by
  have K : (M ↾ A).E=A := restrict_ground_eq
  have HG : ((M ↾ A).comap f).E=univ := chart_ground _ _ (hf.trans K.symm)
  have HI : ∀ Y : Set (Fin m), f '' Y⊆A := fun _=>hf ▸ image_subset_range _ _
  have HE (Y : Set (Fin m)) : zRank ((M ↾ A).comap f) Y=zRank M (f '' Y) := by
    rw [zRank,zRank,eRk_comap,M.restrict_eRk_eq (HI Y)]
  have HC (Y : Set (Fin m)) : zCard (f '' Y)=zCard Y := by
    unfold zCard
    rw [f.injective.encard_image]
  constructor
  · rintro ⟨_,h⟩
    refine ⟨(HI X).trans hA,?_⟩
    intro W hW hn
    let Y := f ⁻¹' W
    have eq : f '' Y=W := image_preimage_eq_of_subset (hW.trans (image_subset_range _ _))
    have hY : Y⊆X := by
      intro i hi
      obtain ⟨j,hj,hij⟩ := hW hi
      exact f.injective hij ▸ hj
    have ne : Y.Nonempty := by
      obtain ⟨e,he⟩ := hn
      obtain ⟨i,hi,hei⟩ := hW he
      exact ⟨i,show f i∈W by rwa [hei]⟩
    have J := h Y hY ne
    rw [HE,←HC Y,eq] at J
    exact J
  · rintro ⟨_,h⟩
    refine ⟨HG ▸ subset_univ _,?_⟩
    intro Y hY hn
    have J := h (f '' Y) (image_mono hY) (hn.image f)
    rwa [HC,←HE] at J

theorem chart_local_count {m n : ℕ} (M : Matroid (Fin n)) (w₁ w₂ : Fin n→ℝ)
    (hnl : ∀ e,M.IsNonloop e) (hgen : LinearIndependent ℚ (fun i=>w₁ i-w₂ i))
    {A : Set (Fin n)} (hA : A⊆M.E) (f : Fin (m+1) ↪ Fin n) (hf : range f=A)
    (S : Finset (Fin (m+1))) :
    (permitted (S.map f) (tropicalAllowed (M ↾ A) w₁ w₂ (S.map f))).card =
      (permitted (S.map f) (fun X => (diagonalDilworth M (fun i _=>hnl i)).Indep
        (X : Set (Fin n)))).card := by
  let L := (M ↾ A).comap f
  have G : range f=(M ↾ A).E := hf.trans restrict_ground_eq.symm
  have hL (i : Fin (m+1)) : L.IsNonloop i := (chart_nonloop _ f i).mpr <|
    (restrict_isNonloop_iff.mpr ⟨hnl _,by rw [←hf]; exact mem_range_self i⟩)
  have hW : LinearIndependent ℚ (fun i=> (w₁∘f) i-(w₂∘f) i) :=
    hgen.comp f f.injective
  let D := diagonalDilworth M (fun i _=>hnl i)
  let D' := diagonalDilworth L (fun i _=>hL i)
  have hI (X : Finset (Fin (m+1))) : D'.Indep (X : Set (Fin (m+1))) ↔
      D.Indep (↑(X.map f) : Set (Fin n)) := by
    rw [Finset.coe_map,diagonalDilworth_indep,diagonalDilworth_indep]
    exact diagonalIndep_restrict_chart M hA f hf X
  rw [←chart_permitted_map f S _ _ (fun X _=>tropicalAllowed_chart _ f G w₁ w₂ S X),
    ←chart_permitted_map f S _ _ (fun X _=>hI X),Finset.card_map,Finset.card_map]
  exact chart_coloring_count_card L (w₁∘f) (w₂∘f) hL hW S

theorem chart_local_count_of_subset {n : ℕ} (M : Matroid (Fin n)) (w₁ w₂ : Fin n→ℝ)
    (hnl : ∀ e,M.IsNonloop e) (hgen : LinearIndependent ℚ (fun i=>w₁ i-w₂ i))
    (U S : Finset (Fin n)) (hU : (U : Set (Fin n))⊆M.E) (hu : U.Nonempty) (hS : S⊆U) :
    (permitted S (tropicalAllowed (M ↾ (U : Set (Fin n))) w₁ w₂ S)).card =
      (permitted S (fun X => (diagonalDilworth M (fun i _=>hnl i)).Indep
        (X : Set (Fin n)))).card := by
  let m := U.card-1
  have HC : Fintype.card ↥(U : Set (Fin n))=m+1 := by
    have H := Finset.card_pos.mpr hu
    change Fintype.card U=m+1
    rw [Fintype.card_coe]
    dsimp [m]
    omega
  let f₀ := (Fintype.equivFinOfCardEq HC).symm
  let f : Fin (m+1) ↪ Fin n := ⟨fun i=>(f₀ i).val,
    fun i j h=>f₀.injective (Subtype.ext h)⟩
  have hf : range f=(U : Set (Fin n)) := by
    ext x; constructor
    · rintro ⟨i,rfl⟩
      exact (f₀ i).property
    · intro hx
      obtain ⟨i,hi⟩ := f₀.surjective ⟨x,hx⟩
      exact ⟨i,congrArg Subtype.val hi⟩
  let S' := S.preimage (f : Fin (m+1)→Fin n) f.injective.injOn
  have hS' : S'.map f=S := by
    ext x; constructor
    · intro hx
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
      exact Finset.mem_preimage.mp hi
    · intro hx
      have hu' : x∈(U : Set (Fin n)) := hS hx
      rw [←hf] at hu'
      obtain ⟨i,rfl⟩ := hu'
      exact Finset.mem_map.mpr ⟨i,Finset.mem_preimage.mpr hx,rfl⟩
  simpa only [hS'] using chart_local_count M w₁ w₂ hnl hgen hU f hf S'

#print axioms chart_local_count
end KiwiLean.Speyer.Structure.Cells
