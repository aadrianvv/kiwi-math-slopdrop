import KiwiLean.P6b.ExactLower
import KiwiLean.P6b.ExactRank

/-! From a poset partitioned into chains to its set of forced
rectangles and the criterion for an allowed word. -/
namespace KiwiLean.P6b.Exact
open Finset
open scoped Classical
noncomputable section

variable {V I : Type} {m : I → ℕ}

def encode (z : Blocks m × Blocks m) : Demand I :=
  ((z.1.1,z.2.1),z.1.2.val+1,m z.2.1-z.2.2.val)

theorem encode_injective : Function.Injective (encode (m := m)) := by
  rintro ⟨⟨a,i⟩,⟨b,j⟩⟩ ⟨⟨c,k⟩,⟨d,l⟩⟩ h
  simp only [encode,Prod.mk.injEq] at h
  obtain ⟨⟨rfl,rfl⟩,h₁,h₂⟩ := h
  have he : i = k := Fin.ext (by omega)
  have he' : j = l := Fin.ext (by omega)
  rw [he,he']

variable [PartialOrder V]

def ChainBoxes (e : Blocks m ≃ V) : Prop :=
  ∀ a, StrictMono (fun i : Fin (m a) ↦ e ⟨a,i⟩)

variable [Fintype I] [DecidableEq I]

def crossPairs (e : Blocks m ≃ V) : Finset (Blocks m × Blocks m) :=
  univ.filter fun z ↦ z.1.1 ≠ z.2.1 ∧ e z.1 < e z.2

def demands (e : Blocks m ≃ V) : Finset (Demand I) :=
  (crossPairs e).image encode

theorem demands_card (e : Blocks m ≃ V) :
    (demands e).card = (crossPairs e).card :=
  card_image_of_injective _ encode_injective

theorem mem_crossPairs (e : Blocks m ≃ V) (x y : Blocks m) :
    (x,y) ∈ crossPairs e ↔ x.1 ≠ y.1 ∧ e x < e y := by
  simp only [crossPairs,mem_filter,mem_univ,true_and]

theorem mem_demands (e : Blocks m ≃ V) (a b : I) (i : Fin (m a)) (j : Fin (m b)) :
    ((a,b),i.val+1,m b-j.val) ∈ demands e ↔ a ≠ b ∧ e ⟨a,i⟩ < e ⟨b,j⟩ := by
  have h := mem_crossPairs e ⟨a,i⟩ ⟨b,j⟩
  refine Iff.trans ?_ h
  constructor
  · intro hm
    obtain ⟨z,hz,he⟩ := mem_image.mp hm
    have he' : encode z = encode (m := m) (⟨a,i⟩,⟨b,j⟩) := he
    have hh : z = (⟨a,i⟩,⟨b,j⟩) := encode_injective he'
    exact hh ▸ hz
  · exact mem_image_of_mem encode

theorem closed_demands (e : Blocks m ≃ V) (hc : ChainBoxes e) :
    ClosedDemands m (demands e) := by
  constructor
  · intro a b i j h
    obtain ⟨⟨⟨c,u⟩,⟨d,v⟩⟩,hz,he⟩ := mem_image.mp h
    simp only [encode,Prod.mk.injEq] at he
    obtain ⟨⟨rfl,rfl⟩,rfl,rfl⟩ := he
    exact ⟨((mem_crossPairs _ _ _).mp hz).1,by omega,by omega,by omega,by omega⟩
  · intro a b i j h
    obtain ⟨⟨⟨c,u⟩,⟨d,v⟩⟩,hz,he⟩ := mem_image.mp h
    simp only [encode,Prod.mk.injEq] at he
    obtain ⟨⟨hc',hd'⟩,hi,hj⟩ := he
    subst c d i j
    obtain ⟨hab,hlt⟩ := (mem_crossPairs _ _ _).mp hz
    rintro ⟨⟨x,y⟩,r,s⟩ hr
    obtain ⟨hx,hy,hr₁,hr₂,hs₁,hs₂⟩ := mem_rectangle.mp hr
    subst x y
    let r' : Fin (m a) := ⟨r-1,by omega⟩
    let s' : Fin (m b) := ⟨m b-s,by omega⟩
    have h₁ : r' ≤ u := Fin.le_def.mpr (show r-1 ≤ u.val by omega)
    have h₂ : v ≤ s' := Fin.le_def.mpr (show v.val ≤ m b-s by omega)
    have hh := (mem_demands e a b r' s').mpr
      ⟨hab,((hc a).monotone h₁).trans_lt (hlt.trans_le ((hc b).monotone h₂))⟩
    rwa [show r'.val+1 = r by exact Nat.sub_add_cancel hr₁,
      show m b-s'.val = s by exact Nat.sub_sub_self (by omega)] at hh

variable {X : Type} [Fintype X] [LinearOrder X] {w : X → I}

theorem accepted_criterion (e : Blocks m ≃ V) (hc : ChainBoxes e) (hw : w ∈ words X m) :
    w ∈ accepted X m (demands e) ↔
      ∀ x y, e x < e y → sorted hw x < sorted hw y := by
  constructor
  · intro h
    rintro ⟨a,i⟩ ⟨b,j⟩ hlt
    by_cases hab : a = b
    · subst b
      exact sorted_strict hw a ((hc a).lt_iff_lt.mp hlt)
    have hn : sorted hw ⟨a,i⟩ ≠ sorted hw ⟨b,j⟩ := fun he ↦
      hlt.ne (congrArg e ((sorted hw).injective he))
    exact lt_of_le_of_ne (le_of_not_gt (fun h' ↦ (mem_sdiff.mp h).2
      (mem_biUnion.mpr ⟨((a,b),i.val+1,m b-j.val),(mem_demands e a b i j).mpr ⟨hab,hlt⟩,
        mem_filter.mpr ⟨hw,(projected_violation hw hab i j).mpr h'⟩⟩))) hn
  · intro h
    refine mem_sdiff.mpr ⟨hw,fun hh ↦ ?_⟩
    obtain ⟨z,hz,hf⟩ := mem_biUnion.mp hh
    obtain ⟨⟨⟨a,i⟩,⟨b,j⟩⟩,hp,rfl⟩ := mem_image.mp hz
    have hh := (mem_crossPairs _ _ _).mp hp
    exact (h _ _ hh.2).not_gt ((projected_violation hw hh.1 i j).mp (mem_filter.mp hf).2)

#print axioms closed_demands
#print axioms accepted_criterion
end
end KiwiLean.P6b.Exact
