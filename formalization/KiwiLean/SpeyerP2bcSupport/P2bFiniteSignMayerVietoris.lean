module

public import KiwiLean.SpeyerP2bcSupport.P2bFiniteSignMatroidCochain

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open scoped Classical BigOperators
variable {E : Type*} [DecidableEq E]

def restrictFamily {F G : Finset E → Prop} (h : ∀ S, F S → G S)
    {n : ℕ} (x : FaceCochain G n) : FaceCochain F n :=
  fun S => x ⟨S.val,h _ S.property.1,S.property.2⟩

theorem restrictFamily_D {F G : Finset E → Prop} (h : ∀ S, F S → G S)
    (df : ∀ {S T}, T ⊆ S → F S → F T) (dg : ∀ {S T}, T ⊆ S → G S → G T)
    (n : ℕ) (x : FaceCochain G n) :
    restrictFamily h (faceCochainD G dg n x) =
      faceCochainD F df n (restrictFamily h x) := rfl

noncomputable def extendFamily {F G : Finset E → Prop} {n : ℕ}
    (x : FaceCochain F n) : FaceCochain G n :=
  fun S => if h : F S.val then x ⟨S.val,h,S.property.2⟩ else 0

abbrev interFamily (F G : Finset E → Prop) (S : Finset E) := F S ∧ G S
abbrev unionFamily (F G : Finset E → Prop) (S : Finset E) := F S ∨ G S

omit [DecidableEq E] in
theorem interFamily_down {F G : Finset E → Prop}
    (df : ∀ {S T}, T ⊆ S → F S → F T) (dg : ∀ {S T}, T ⊆ S → G S → G T)
    {S T : Finset E} (h : T ⊆ S) : interFamily F G S → interFamily F G T :=
  fun hS => ⟨df h hS.1,dg h hS.2⟩

omit [DecidableEq E] in
theorem unionFamily_down {F G : Finset E → Prop}
    (df : ∀ {S T}, T ⊆ S → F S → F T) (dg : ∀ {S T}, T ⊆ S → G S → G T)
    {S T : Finset E} (h : T ⊆ S) : unionFamily F G S → unionFamily F G T :=
  fun hS => hS.elim (fun hS => Or.inl (df h hS)) (fun hS => Or.inr (dg h hS))

noncomputable def glueFamily {F G : Finset E → Prop} {n : ℕ}
    (x : FaceCochain F n) (y : FaceCochain G n) : FaceCochain (unionFamily F G) n :=
  fun S => if h : F S.val then x ⟨S.val,h,S.property.2⟩
    else y ⟨S.val,S.property.1.resolve_left h,S.property.2⟩

omit [DecidableEq E] in
theorem glueFamily_left {F G : Finset E → Prop} {n : ℕ}
    (x : FaceCochain F n) (y : FaceCochain G n) :
    restrictFamily (G:=unionFamily F G) (fun _ => Or.inl) (glueFamily x y) = x := by
  funext S
  exact dite_eq_left S.property.1

omit [DecidableEq E] in
theorem glueFamily_right {F G : Finset E → Prop} {n : ℕ}
    (x : FaceCochain F n) (y : FaceCochain G n)
    (eq : restrictFamily (F:=interFamily F G) (fun _ h => h.1) x =
      restrictFamily (F:=interFamily F G) (fun _ h => h.2) y) :
    restrictFamily (G:=unionFamily F G) (fun _ => Or.inr) (glueFamily x y) = y := by
  funext S
  change (if h : F S.val then x ⟨S.val,h,S.property.2⟩ else y S) = y S
  split
  · rename_i h
    exact congrFun eq ⟨S.val,⟨h,S.property.1⟩,S.property.2⟩
  · rfl

omit [DecidableEq E] in
theorem union_cochain_zero {F G : Finset E → Prop} {n : ℕ}
    (z : FaceCochain (unionFamily F G) n)
    (hl : restrictFamily (F:=F) (fun _ => Or.inl) z = 0)
    (hr : restrictFamily (F:=G) (fun _ => Or.inr) z = 0) : z = 0 := by
  funext S
  rcases S.property.1 with h | h
  · exact congrFun hl ⟨S.val,h,S.property.2⟩
  · exact congrFun hr ⟨S.val,h,S.property.2⟩

theorem concentrated_of_inter_and_cone {F G : Finset E → Prop}
    (df : ∀ {S T}, T ⊆ S → F S → F T) (dg : ∀ {S T}, T ⊆ S → G S → G T)
    (e : E) (cone : ∀ S, unionFamily F G S → unionFamily F G (insert e S)) (r : ℕ)
    (hi : concentratedCochain (interFamily F G) (interFamily_down df dg) r) :
    concentratedCochain F df r := by
  let du : ∀ {S T}, T ⊆ S → unionFamily F G S → unionFamily F G T := unionFamily_down df dg
  let L : ∀ {S}, interFamily F G S → F S := fun h => h.1
  refine ⟨?_,?_⟩
  · intro hn
    apply le_antisymm ?_ bot_le
    intro x hx
    have xi : restrictFamily (fun _ => L) x = 0 := by
      have hh : restrictFamily (fun _ => L) x ∈ (faceCochainD _ (interFamily_down df dg) 0).ker := by
        rw [LinearMap.mem_ker,← restrictFamily_D _ (interFamily_down df dg) df,LinearMap.mem_ker.mp hx]
        rfl
      rw [hi.1 hn,Submodule.mem_bot] at hh
      exact hh
    let z := glueFamily x (0 : FaceCochain G 0)
    have zl : restrictFamily (F:=F) (fun _ => Or.inl) z = x := glueFamily_left x (0 : FaceCochain G 0)
    have zr := glueFamily_right x (0 : FaceCochain G 0) (by exact xi)
    have hz : faceCochainD _ du 0 z = 0 := by
      apply union_cochain_zero
      · rw [restrictFamily_D _ df du,zl,LinearMap.mem_ker.mp hx]
      · rw [restrictFamily_D _ dg du,zr,map_zero]
    have H : z ∈ (faceCochainD _ du 0).ker := LinearMap.mem_ker.mpr hz
    rw [coloop_cochains_exact_zero _ du e cone,Submodule.mem_bot] at H
    rw [← zl,H]
    rfl
  · intro n hn
    apply le_antisymm
    · rintro x ⟨b,rfl⟩
      exact LinearMap.mem_ker.mpr (faceCochainD_square_zero F df n b)
    · intro x hx
      have hh : restrictFamily (fun _ => L) x ∈ (faceCochainD _ (interFamily_down df dg) (n+1)).ker := by
        rw [LinearMap.mem_ker,← restrictFamily_D _ (interFamily_down df dg) df,LinearMap.mem_ker.mp hx]
        rfl
      rw [← hi.2 n hn] at hh
      obtain ⟨b,hb⟩ := hh
      let a : FaceCochain F n := extendFamily b
      have ha : restrictFamily (fun _ => L) a = b := by
        funext S
        exact dite_eq_left S.property.1
      let x' := x-faceCochainD F df n a
      have xi : restrictFamily (fun _ => L) x' = 0 := by
        change restrictFamily (fun _ => L) x - restrictFamily (fun _ => L) (faceCochainD F df n a) = 0
        rw [restrictFamily_D _ (interFamily_down df dg) df,ha,hb,sub_self]
      have hx' : faceCochainD F df (n+1) x' = 0 := by
        rw [map_sub,LinearMap.mem_ker.mp hx,faceCochainD_square_zero,sub_zero]
      let z := glueFamily x' (0 : FaceCochain G (n+1))
      have zl : restrictFamily (F:=F) (fun _ => Or.inl) z = x' := glueFamily_left x' (0 : FaceCochain G (n+1))
      have zr := glueFamily_right x' (0 : FaceCochain G (n+1)) (by exact xi)
      have hz : faceCochainD _ du (n+1) z = 0 := by
        apply union_cochain_zero
        · rw [restrictFamily_D _ df du,zl,hx']
        · rw [restrictFamily_D _ dg du,zr,map_zero]
      have H : z ∈ (faceCochainD _ du (n+1)).ker := LinearMap.mem_ker.mpr hz
      rw [← coloop_cochains_exact_positive _ du e cone n] at H
      obtain ⟨w,hw⟩ := H
      refine ⟨restrictFamily (G:=unionFamily F G) (fun _ => Or.inl) w + a,?_⟩
      rw [map_add,← restrictFamily_D _ df du,hw,zl]
      exact sub_add_cancel _ _

#print axioms concentrated_of_inter_and_cone
end KiwiLean.Speyer.Structure.Cells
