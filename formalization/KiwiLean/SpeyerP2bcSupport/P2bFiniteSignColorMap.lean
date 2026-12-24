module

public import KiwiLean.SpeyerP2bcSupport.P2bFiniteSignEndpoints

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open scoped Classical
open scoped BigOperators
variable {E : Type*} [DecidableEq E]

abbrev FiberBasis (F : Finset E → Finset E → Prop) (J S : Finset E) :=
  {T : Finset E // T ⊆ S \ J ∧ liveFiber F J S T}

def fiberForget {F : Finset E → Finset E → Prop}
    (hF : ∀ S T e, F S T → F (S.erase e) (T.erase e))
    {J S : Finset E} (e : E) (x : FiberBasis F J S) : FiberBasis F J (S.erase e) :=
  ⟨x.val.erase e,by
    intro i hi
    obtain ⟨hn,hx⟩ := Finset.mem_erase.mp hi
    obtain ⟨hiS,hiJ⟩ := Finset.mem_sdiff.mp (x.property.1 hx)
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hn,hiS⟩,hiJ⟩,
    liveFiber_erase F hF J S x.val (e:=e) x.property.2⟩

theorem fiberForget_surjective_of_no_double {F : Finset E → Finset E → Prop}
    (hF : ∀ S T e, F S T → F (S.erase e) (T.erase e))
    {J S : Finset E} {e : E} (he : e ∈ S) (hj : e ∉ J)
    (hgood : ∀ T ⊆ S \ insert e J, liveFiber F J (S.erase e) T →
      liveFiber F J S T ∨ liveFiber F J S (insert e T)) :
    Function.Surjective (fiberForget hF (J:=J) (S:=S) e) := by
  intro x
  have HX : x.val ⊆ S \ insert e J := by
    intro i hi
    obtain ⟨s,j⟩ := Finset.mem_sdiff.mp (x.property.1 hi)
    obtain ⟨hne,hiS⟩ := Finset.mem_erase.mp s
    exact Finset.mem_sdiff.mpr ⟨hiS,by simp [hne,j]⟩
  have ne : e ∉ x.val := fun hm=>(Finset.mem_erase.mp (Finset.mem_sdiff.mp (x.property.1 hm)).1).1 rfl
  rcases hgood x.val HX x.property.2 with h|h
  · have H : x.val ⊆ S \ J := by
      intro i hi
      obtain ⟨hs,hn⟩ := Finset.mem_sdiff.mp (HX hi)
      exact Finset.mem_sdiff.mpr ⟨hs,fun hJ=>hn (Finset.mem_insert_of_mem hJ)⟩
    exact ⟨⟨x.val,H,h⟩,Subtype.ext (Finset.erase_eq_of_notMem ne)⟩
  · have H : insert e x.val ⊆ S \ J := by
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl|hi
      · exact Finset.mem_sdiff.mpr ⟨he,hj⟩
      · obtain ⟨s,j⟩ := Finset.mem_sdiff.mp (x.property.1 hi)
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_erase s,j⟩
    exact ⟨⟨insert e x.val,H,h⟩,Subtype.ext (Finset.erase_insert ne)⟩

theorem fiberForget_surjective {F : Finset E → Finset E → Prop}
    (hF : ∀ S T e, F S T → F (S.erase e) (T.erase e))
    (c : Finset E → ℤ)
    (h₀ : ∀ S, fiberCount F ∅ S = ∑ T ∈ S.powerset, c T)
    (h₁ : ∀ S J, S ⊆ J → fiberCount F J S = c S)
    {J S : Finset E} {e : E} (he : e ∈ S) (hj : e ∉ J) :
    Function.Surjective (fiberForget hF (J:=J) (S:=S) e) :=
  fiberForget_surjective_of_no_double hF he hj
    (fun _ hT h => no_double_killed_fiber F hF c h₀ h₁ he hj hT h)

/-- In characteristic two, multiplication by the color difference is
pullback of coordinate functions along the forgetful map. -/
def fiberDifferenceMap {F : Finset E → Finset E → Prop}
    (hF : ∀ S T e, F S T → F (S.erase e) (T.erase e)) (J S : Finset E) (e : E) :
    (FiberBasis F J (S.erase e) → ZMod 2) →ₗ[ZMod 2] (FiberBasis F J S → ZMod 2) where
  toFun x b := x (fiberForget hF e b)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem fiberDifferenceMap_injective {F : Finset E → Finset E → Prop}
    (hF : ∀ S T e, F S T → F (S.erase e) (T.erase e))
    (c : Finset E → ℤ)
    (h₀ : ∀ S, fiberCount F ∅ S = ∑ T ∈ S.powerset, c T)
    (h₁ : ∀ S J, S ⊆ J → fiberCount F J S = c S)
    {J S : Finset E} {e : E} (he : e ∈ S) (hj : e ∉ J) :
    Function.Injective (fiberDifferenceMap hF J S e) := by
  intro a b hab
  funext t
  obtain ⟨s,rfl⟩ := fiberForget_surjective hF c h₀ h₁ he hj t
  exact congrFun hab s

#print axioms fiberDifferenceMap_injective
end KiwiLean.Speyer.Structure.Cells
