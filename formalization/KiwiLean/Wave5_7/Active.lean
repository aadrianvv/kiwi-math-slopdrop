import KiwiLean.Wave5_7.WidthBridge

namespace KiwiLean.Wave5_7

open Relation Finset
open scoped Classical
variable {T : Type*} [Fintype T]

def RootedIndex.upEdge (D : RootedIndex T) (a b : T) : Prop := a ≠ D.root ∧ D.parent a = b

noncomputable def RootedIndex.activeOf (D : RootedIndex T) (homes : Finset T) : Finset T :=
  Finset.univ.filter (fun t => ∃ a ∈ homes, ReflTransGen D.upEdge a t)

theorem RootedIndex.mem_activeOf (D : RootedIndex T) (homes : Finset T) (t : T) :
    t ∈ D.activeOf homes ↔ ∃ a ∈ homes, ReflTransGen D.upEdge a t := by
  simp [RootedIndex.activeOf]

theorem RootedIndex.homes_active (D : RootedIndex T) (homes : Finset T) :
    homes ⊆ D.activeOf homes := by
  intro t ht
  exact (D.mem_activeOf homes t).mpr ⟨t,ht,ReflTransGen.refl⟩

theorem RootedIndex.parent_active (D : RootedIndex T) (homes : Finset T) (t : T)
    (ht : t ∈ D.activeOf homes) (hne : t ≠ D.root) : D.parent t ∈ D.activeOf homes := by
  obtain ⟨a,ha,hr⟩ := (D.mem_activeOf homes t).mp ht
  exact (D.mem_activeOf homes _).mpr ⟨a,ha,hr.tail ⟨hne,rfl⟩⟩

theorem RootedIndex.nonhome_child (D : RootedIndex T) (homes : Finset T) (t : T)
    (ht : t ∈ D.activeOf homes) (hne : t ∉ homes) :
    ∃ c ∈ activeChildren D.parent (D.activeOf homes) D.root t, True := by
  obtain ⟨a,ha,hr⟩ := (D.mem_activeOf homes t).mp ht
  cases hr with
  | refl => exact (hne ha).elim
  | @tail x y hx hy =>
    have H := (D.mem_activeOf homes x).mpr ⟨a,ha,hx⟩
    exact ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hy.1,H⟩,hy.2⟩,trivial⟩

noncomputable def RootedIndex.homeCore (D : RootedIndex T) (homes : Finset T) (hr : D.root ∈ homes) :
    RootedCore D := by
  let active := D.activeOf homes
  let core := activeCore D.parent active homes D.root
  refine ⟨active,core,?_,?_,D.parent_active homes,?_⟩
  · exact Finset.union_subset (D.homes_active homes)
      ((Finset.filter_subset _ _).trans Finset.sdiff_subset)
  · exact Finset.mem_union.mpr (Or.inl hr)
  · intro t hA hC
    have hn : t ∉ homes := fun he => hC (Finset.mem_union.mpr (Or.inl he))
    have hlt : ¬ 2 ≤ (activeChildren D.parent active D.root t).card := fun h =>
      hC (Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨hA,hn⟩, h⟩)))
    obtain ⟨c,hc,_⟩ := D.nonhome_child homes t hA hn
    have he : (activeChildren D.parent active D.root t).card = 1 := by
      have hp : 0 < (activeChildren D.parent active D.root t).card := Finset.card_pos.mpr ⟨c,hc⟩
      omega
    obtain ⟨d,hd⟩ := Finset.card_eq_one.mp he
    have H (b : T) : b ∈ activeChildren D.parent active D.root t ↔ b ∈ active ∧
        b ≠ D.root ∧ D.parent b = t := by
      simp [activeChildren, Finset.mem_erase,and_assoc,and_left_comm]
    refine ⟨d,(H d).mp (hd.symm ▸ Finset.mem_singleton_self _),?_⟩
    intro b hb
    have h := (H b).mpr hb
    rw [hd] at h
    exact Finset.mem_singleton.mp h

theorem RootedIndex.homeCore_card (D : RootedIndex T) (homes : Finset T) (hr : D.root ∈ homes) :
    (D.homeCore homes hr).core.card ≤ 2*homes.card-1 := by
  apply activeCore_card_le _ _ _ _ (D.homes_active homes) hr
  · intro t ht
    obtain ⟨hne,hA⟩ := Finset.mem_erase.mp ht
    exact D.parent_active homes t hA hne
  · intro t ht
    obtain ⟨hA,hN⟩ := Finset.mem_sdiff.mp ht
    obtain ⟨c,hc,_⟩ := D.nonhome_child homes t hA hN
    exact Finset.card_pos.mpr ⟨c,hc⟩

#print axioms RootedIndex.homeCore_card
end KiwiLean.Wave5_7
