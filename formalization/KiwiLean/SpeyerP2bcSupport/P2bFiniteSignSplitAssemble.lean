module

public import KiwiLean.SpeyerP2bcSupport.P2bFiniteSignSplitDifferential

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open scoped Classical BigOperators
variable {E : Type*} [DecidableEq E]

noncomputable def extendDelete {F : Finset E → Prop} (e : E) {n : ℕ}
    (x : FaceCochain (deleteFaces F e) n) : FaceCochain F n :=
  fun S=>if h : e∉S.val then x ⟨S.val,⟨S.property.1,h⟩,S.property.2⟩ else 0

noncomputable def extendContract {F : Finset E → Prop} (e : E) {n : ℕ}
    (x : FaceCochain (contractFaces F e) n) : FaceCochain F (n+1) :=
  fun S=>Sum.elim (fun _=>0) x (faceSplit F e n S)

@[simp] theorem restrictDelete_extendDelete {F : Finset E → Prop} (e : E) {n : ℕ}
    (x : FaceCochain (deleteFaces F e) n) : restrictDelete e (extendDelete e x) = x := by
  funext S
  exact dite_eq_left S.property.1.2

@[simp] theorem restrictDelete_extendContract {F : Finset E → Prop} (e : E) {n : ℕ}
    (x : FaceCochain (contractFaces F e) n) : restrictDelete e (extendContract e x) = 0 := by
  funext S
  have H := (faceSplit F e n).apply_symm_apply (Sum.inl S)
  change (faceSplit F e n) (includeDelete S) = Sum.inl S at H
  simp only [restrictDelete,extendContract,H,Sum.elim_inl,Pi.zero_apply]

@[simp] theorem restrictContract_extendContract {F : Finset E → Prop} (e : E) {n : ℕ}
    (x : FaceCochain (contractFaces F e) n) : restrictContract e (extendContract e x) = x := by
  funext S
  have H := (faceSplit F e n).apply_symm_apply (Sum.inr S)
  change (faceSplit F e n) (includeContract S) = Sum.inr S at H
  simp only [restrictContract,extendContract,H,Sum.elim_inr]

theorem faceCochain_split_ext {F : Finset E → Prop} (e : E) {n : ℕ}
    {x y : FaceCochain F (n+1)}
    (hd : restrictDelete e x = restrictDelete e y)
    (hc : restrictContract e x = restrictContract e y) : x=y := by
  funext S
  rcases (faceSplit F e n).symm.surjective S with ⟨a,rfl⟩
  rcases a with T|T
  · exact congrFun hd T
  · exact congrFun hc T

theorem unmark_vanish {F : Finset E → Prop}
    (down : ∀ {S T}, T ⊆ S → F S → F T) {e : E} {n : ℕ}
    {x : FaceCochain F n} (hd : restrictDelete e x = 0)
    (S : FacesAt (contractFaces F e) n) :
    x (unmarkFace down S) = 0 := by
  let T : FacesAt (deleteFaces F e) n :=
    ⟨S.val,⟨(unmarkFace down S).property.1,S.property.1.2⟩,S.property.2⟩
  exact congrFun hd T

theorem restricted_contraction_cycle {F : Finset E → Prop}
    (down : ∀ {S T}, T ⊆ S → F S → F T) (e : E) (n : ℕ)
    (x : FaceCochain F (n+1)) (h : faceCochainD F down (n+1) x=0)
    (hd : restrictDelete e x = 0) :
    faceCochainD (contractFaces F e) (contractFaces_down down) n (restrictContract e x) = 0 := by
  funext S
  have H := restrictContract_D down e n x S
  rw [h,unmark_vanish down hd S,zero_add] at H
  exact H.symm

theorem faceExact_of_split_positive {F : Finset E → Prop}
    (down : ∀ {S T}, T ⊆ S → F S → F T) (e : E) (n : ℕ)
    (hD : (faceCochainD (deleteFaces F e) (deleteFaces_down down) (n+1)).range =
          (faceCochainD (deleteFaces F e) (deleteFaces_down down) (n+2)).ker)
    (hC : (faceCochainD (contractFaces F e) (contractFaces_down down) n).range =
          (faceCochainD (contractFaces F e) (contractFaces_down down) (n+1)).ker) :
    (faceCochainD F down (n+1)).range = (faceCochainD F down (n+2)).ker := by
  apply le_antisymm
  · rintro x ⟨y,rfl⟩
    exact LinearMap.mem_ker.mpr (faceCochainD_square_zero F down (n+1) y)
  · intro x hx
    have Hx := LinearMap.mem_ker.mp hx
    have Hd : restrictDelete e x ∈
        (faceCochainD (deleteFaces F e) (deleteFaces_down down) (n+2)).ker := by
      apply LinearMap.mem_ker.mpr
      rw [←restrictDelete_D down e, Hx]
      rfl
    obtain ⟨a,ha⟩ := LinearMap.mem_range.mp (hD.symm ▸ Hd)
    let w := extendDelete e a
    let y := x-faceCochainD F down (n+1) w
    have hy : faceCochainD F down (n+2) y = 0 := by
      rw [show y = x-faceCochainD F down (n+1) w from rfl, map_sub,Hx,
        faceCochainD_square_zero,sub_zero]
    have hdy : restrictDelete e y = 0 := by
      change restrictDelete e (x-faceCochainD F down (n+1) w) = 0
      have A : restrictDelete e (faceCochainD F down (n+1) w) = restrictDelete e x := by
        rw [restrictDelete_D down e]
        simpa [w] using ha
      funext U
      exact sub_eq_zero.mpr (congrFun A U).symm
    have Hc := LinearMap.mem_ker.mpr (restricted_contraction_cycle down e (n+1) y hy hdy)
    obtain ⟨b,hb⟩ := LinearMap.mem_range.mp (hC.symm ▸ Hc)
    let v := extendContract e b
    have V : faceCochainD F down (n+1) v = y := by
      apply faceCochain_split_ext e
      · rw [restrictDelete_D down e, hdy]
        simp [v]
      · funext U
        rw [restrictContract_D down e n v U]
        dsimp only [v]
        rw [unmark_vanish down (restrictDelete_extendContract e b) U, zero_add]
        simpa [v] using congrFun hb U
    exact ⟨w+v,by rw [map_add,V]; dsimp [y]; abel⟩

theorem faceExact_of_split_one {F : Finset E → Prop}
    (down : ∀ {S T}, T ⊆ S → F S → F T) (e : E)
    (hD : (faceCochainD (deleteFaces F e) (deleteFaces_down down) 0).range =
          (faceCochainD (deleteFaces F e) (deleteFaces_down down) 1).ker)
    (hC : (faceCochainD (contractFaces F e) (contractFaces_down down) 0).ker = ⊥) :
    (faceCochainD F down 0).range = (faceCochainD F down 1).ker := by
  apply le_antisymm
  · rintro x ⟨y,rfl⟩
    exact LinearMap.mem_ker.mpr (faceCochainD_square_zero F down 0 y)
  · intro x hx
    have Hx := LinearMap.mem_ker.mp hx
    have Hd : restrictDelete e x ∈
        (faceCochainD (deleteFaces F e) (deleteFaces_down down) 1).ker := by
      apply LinearMap.mem_ker.mpr
      rw [←restrictDelete_D down e,Hx]
      rfl
    obtain ⟨a,ha⟩ := LinearMap.mem_range.mp (hD.symm ▸ Hd)
    let w := extendDelete e a
    let y := x-faceCochainD F down 0 w
    have hy : faceCochainD F down 1 y = 0 := by
      rw [show y = x-faceCochainD F down 0 w from rfl, map_sub,Hx,
        faceCochainD_square_zero,sub_zero]
    have hdy : restrictDelete e y = 0 := by
      change restrictDelete e (x-faceCochainD F down 0 w) = 0
      have A : restrictDelete e (faceCochainD F down 0 w) = restrictDelete e x := by
        rw [restrictDelete_D down e]
        simpa [w] using ha
      funext U
      exact sub_eq_zero.mpr (congrFun A U).symm
    have Hc := LinearMap.mem_ker.mpr (restricted_contraction_cycle down e 0 y hy hdy)
    have hcy : restrictContract e y = 0 := by
      rw [hC] at Hc
      simpa using Hc
    have Y : y=0 := faceCochain_split_ext e hdy hcy
    exact ⟨w,(sub_eq_zero.mp Y).symm⟩

theorem faceExact_of_split_zero {F : Finset E → Prop}
    (down : ∀ {S T}, T ⊆ S → F S → F T) (e : E)
    (hD : (faceCochainD (deleteFaces F e) (deleteFaces_down down) 0).ker = ⊥) :
    (faceCochainD F down 0).ker = ⊥ := by
  apply le_antisymm ?_ bot_le
  intro x hx
  have Hx := LinearMap.mem_ker.mp hx
  have Hd : restrictDelete e x ∈
        (faceCochainD (deleteFaces F e) (deleteFaces_down down) 0).ker := by
    apply LinearMap.mem_ker.mpr
    rw [←restrictDelete_D down e,Hx]
    rfl
  rw [hD] at Hd
  have hdx : restrictDelete e x = 0 := by simpa using Hd
  suffices hh : x=0 by rw [hh]; exact Submodule.zero_mem _
  funext S
  have h : S.val=∅ := Finset.card_eq_zero.mp S.property.2
  let T : FacesAt (deleteFaces F e) 0 :=
    ⟨S.val,⟨S.property.1,by simp [h]⟩,S.property.2⟩
  exact congrFun hdx T

#print axioms faceExact_of_split_zero
#print axioms faceExact_of_split_one
#print axioms faceExact_of_split_positive
#print axioms faceCochain_split_ext
#print axioms restricted_contraction_cycle
end KiwiLean.Speyer.Structure.Cells
