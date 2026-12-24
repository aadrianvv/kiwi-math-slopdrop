module

public import KiwiLean.SpeyerP2bcSupport.P2bFiniteSignIndependenceCochain

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open scoped BigOperators Classical
variable {E : Type*} [DecidableEq E]

abbrev addFace (F : Finset E → Prop) (e : E) (cone : ∀ S, F S → F (insert e S))
    {n : ℕ} (S : FacesAt F n) (h : e∉S.val) : FacesAt F (n+1) :=
  ⟨insert e S.val,cone _ S.property.1,by rw [Finset.card_insert_of_notMem h,S.property.2]⟩

noncomputable def faceCochainH (F : Finset E → Prop) (e : E)
    (cone : ∀ S, F S → F (insert e S)) {n : ℕ}
    (x : FaceCochain F (n+1)) (S : FacesAt F n) : ZMod 2 :=
  if h : e∉S.val then x (addFace F e cone S h) else 0

theorem coloop_contract_positive (F : Finset E → Prop)
    (down : ∀ {S T}, T ⊆ S → F S → F T) (e : E)
    (cone : ∀ S, F S → F (insert e S)) (n : ℕ) (x : FaceCochain F (n+1)) :
    faceCochainD F down n (faceCochainH F e cone x) +
      faceCochainH F e cone (faceCochainD F down (n+1) x) = x := by
  funext S
  change (∑ i : S.val, faceCochainH F e cone x (eraseFace F down S i i.property)) +
    faceCochainH F e cone (faceCochainD F down (n+1) x) S = x S
  by_cases h : e ∈ S.val
  · have H : faceCochainH F e cone (faceCochainD F down (n+1) x) S = 0 := by
      exact dite_eq_right (not_not_intro h)
    rw [H,add_zero,Finset.sum_eq_single (⟨e,h⟩ : S.val)]
    · unfold faceCochainH
      have hn : e∉S.val.erase e := Finset.notMem_erase _ _
      rw [dite_eq_left hn]
      congr 1
      exact Subtype.ext (Finset.insert_erase h)
    · intro i _ hi
      have hne : e ≠ (i : E) := fun heq => hi (Subtype.ext heq.symm)
      unfold faceCochainH
      exact dite_eq_right (not_not_intro (Finset.mem_erase.mpr ⟨hne,h⟩))
    · simp
  · unfold faceCochainH at *
    rw [dite_eq_left h]
    let g (i : E) : ZMod 2 := if p : F (insert e (S.val.erase i)) ∧ (insert e (S.val.erase i)).card=n+1
      then x ⟨_,p⟩ else 0
    have H₁ : (∑ i : S.val, if hn : e∉(eraseFace F down S i i.property).val
        then x (addFace F e cone (eraseFace F down S i i.property) hn) else 0) = ∑ i∈S.val,g i := by
      conv_rhs => rw [←Finset.sum_coe_sort]
      apply Finset.sum_congr rfl
      intro i _
      have hn : e ∉ S.val.erase i := fun hi=>h (Finset.mem_of_mem_erase hi)
      rw [dite_eq_left hn]
      unfold g
      rw [dite_eq_left (addFace F e cone (eraseFace F down S i i.property) hn).property]
    have H₂ : faceCochainD F down (n+1) x (addFace F e cone S h) = x S + ∑ i∈S.val,g i := by
      let g' (i : E) : ZMod 2 :=
        if p : F ((insert e S.val).erase i) ∧ ((insert e S.val).erase i).card=n+1
        then x ⟨_,p⟩ else 0
      have H₃ : faceCochainD F down (n+1) x (addFace F e cone S h) =
          ∑ i∈insert e S.val,g' i := by
        change (∑ i : ↥(insert e S.val), x (eraseFace F down (addFace F e cone S h) i i.property)) = _
        conv_rhs => rw [←Finset.sum_coe_sort]
        apply Finset.sum_congr rfl
        intro i _
        unfold g'
        rw [dite_eq_left (eraseFace F down (addFace F e cone S h) i i.property).property]
      rw [H₃,Finset.sum_insert h]
      congr 1
      · simp [g',Finset.erase_insert h,S.property.1,S.property.2]
      · apply Finset.sum_congr rfl
        intro i hi
        have hn : e ≠ i := fun eq=>h (eq.symm ▸ hi)
        simp only [g',g,Finset.erase_insert_of_ne hn]
    rw [H₁,H₂,add_left_comm,←two_mul]
    change x S + ((↑(2:ℕ) : ZMod 2) * _) = x S
    rw [ZMod.natCast_self,zero_mul,add_zero]

theorem coloop_contract_zero (F : Finset E → Prop)
    (down : ∀ {S T}, T ⊆ S → F S → F T) (e : E)
    (cone : ∀ S, F S → F (insert e S)) (x : FaceCochain F 0) :
    faceCochainH F e cone (faceCochainD F down 0 x) = x := by
  funext S
  have H : S.val = ∅ := Finset.card_eq_zero.mp S.property.2
  have he : e ∉ S.val := by simp [H]
  unfold faceCochainH
  rw [dite_eq_left he]
  change (∑ i : ↥(insert e S.val), x (eraseFace F down (addFace F e cone S he) i i.property)) = _
  rw [Finset.sum_eq_single (⟨e,Finset.mem_insert_self _ _⟩ : ↥(insert e S.val))]
  · exact congrArg x (Subtype.ext (Finset.erase_insert he))
  · intro j _ hj
    have HJ : j.val = e := (Finset.mem_insert.mp j.property).resolve_right (fun hj =>
      Finset.notMem_empty j.val (H ▸ hj))
    exact (hj (Subtype.ext HJ)).elim
  · simp

theorem coloop_cochains_exact_positive (F : Finset E → Prop)
    (down : ∀ {S T}, T ⊆ S → F S → F T) (e : E)
    (cone : ∀ S, F S → F (insert e S)) (n : ℕ) :
    (faceCochainD F down n).range = (faceCochainD F down (n+1)).ker := by
  apply le_antisymm
  · rintro x ⟨y,rfl⟩
    exact LinearMap.mem_ker.mpr (faceCochainD_square_zero F down n y)
  · intro x hx
    refine ⟨faceCochainH F e cone x,?_⟩
    have H := coloop_contract_positive F down e cone n x
    rw [LinearMap.mem_ker.mp hx] at H
    have hz : faceCochainH F e cone (0 : FaceCochain F (n+2)) = 0 := by
      funext U
      unfold faceCochainH
      split <;> rfl
    rwa [hz,add_zero] at H

theorem coloop_cochains_exact_zero (F : Finset E → Prop)
    (down : ∀ {S T}, T ⊆ S → F S → F T) (e : E)
    (cone : ∀ S, F S → F (insert e S)) :
    (faceCochainD F down 0).ker = ⊥ := by
  apply le_antisymm ?_ bot_le
  intro x hx
  have H := coloop_contract_zero F down e cone x
  rw [LinearMap.mem_ker.mp hx] at H
  have hz : faceCochainH F e cone (0 : FaceCochain F 1) = 0 := by
    funext U
    unfold faceCochainH
    split <;> rfl
  rw [hz] at H
  rw [←H]
  exact Submodule.zero_mem _

#print axioms coloop_cochains_exact_positive
#print axioms coloop_cochains_exact_zero
#print axioms coloop_contract_positive
end KiwiLean.Speyer.Structure.Cells
