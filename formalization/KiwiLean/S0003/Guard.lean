import KiwiLean.S0003.SharedCell

/-! A finite pattern test. The anchor and the prescribed hits share
an open chamber, and none of the excluded offsets lies in it. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real
open scoped Topology
namespace Arrangement

variable {α : Type*} [DecidableEq α] {d : ℕ}

def Guard (F : α → Form d) (a : α → ℝ) (s : Finset α)
    (x : Coord d) (Y Z : Finset (Coord d)) : Prop :=
  ∃ t ∈ s.powerset, (∀ y ∈ cluster Y, x+y ∈ chamber F a s t) ∧
    ∀ z ∈ Z, x+z ∉ chamber F a s t

variable (F : α → Form d) (a : α → ℝ) (s : Finset α) (x : Coord d)

lemma guard_empty (Y : Finset (Coord d)) :
    Guard F a s x Y ∅ ↔ Joined F a s x Y := by simp [Guard,Joined]

lemma guard_anchor (Z : Finset (Coord d)) :
    Guard F a s x ∅ Z ↔ ∃ t ∈ s.powerset, x ∈ chamber F a s t ∧
      ∀ z ∈ Z, x+z ∉ chamber F a s t := by simp [Guard,cluster]

lemma guard_mono {Y Y' Z Z' : Finset (Coord d)} (l : Y ⊆ Y') (r : Z ⊆ Z')
    (h : Guard F a s x Y' Z') : Guard F a s x Y Z := by
  obtain ⟨t,g,u,v⟩ := h
  exact ⟨t,g,fun y b => u y (Finset.insert_subset_insert 0 l b),fun z b => v z (r b)⟩

lemma guard_insert (Y Z : Finset (Coord d)) (z : Coord d) :
    Guard F a s x Y (insert z Z) ↔ Guard F a s x Y Z ∧ ¬Guard F a s x (insert z Y) Z := by
  constructor
  · intro h
    refine ⟨guard_mono _ _ _ _ (Finset.Subset.refl _) (Finset.subset_insert _ _) h,?_⟩
    obtain ⟨t,g,u,v⟩ := h
    rintro ⟨r,k,i,_⟩
    have H : x ∈ chamber F a s t := by simpa using u 0 (Finset.mem_insert_self _ _)
    have J : x ∈ chamber F a s r := by simpa using i 0 (Finset.mem_insert_self _ _)
    obtain rfl := unique_sign _ _ g k H J
    exact v z (Finset.mem_insert_self _ _) (i z (Finset.mem_insert_of_mem
      (Finset.mem_insert_self _ _)))
  rintro ⟨⟨t,g,u,v⟩,b⟩
  refine ⟨t,g,u,?_⟩
  intro y hy k
  rcases Finset.mem_insert.mp hy with rfl|e
  · apply b
    refine ⟨t,g,?_,v⟩
    intro w q
    rcases Finset.mem_insert.mp q with rfl|q
    · exact u _ (Finset.mem_insert_self _ _)
    rcases Finset.mem_insert.mp q with rfl|q
    · exact k
    exact u w (Finset.mem_insert_of_mem q)
  exact v y e k

end Arrangement
end KiwiLean.S0003
