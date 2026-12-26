import KiwiLean.S0003.VertexLaw

/-! Common-cell events for finitely many offsets. Signed plane
parameters turn these into intervals of forbidden offsets. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real
open scoped Topology
namespace Arrangement

variable {α : Type*} [DecidableEq α] {d : ℕ}

abbrev cluster (Y : Finset (Coord d)) := insert 0 Y

def large (Y : Finset (Coord d)) (f : Form d) :=
  (cluster Y).sup' (Finset.insert_nonempty _ _) (fun y => f y)

def small (Y : Finset (Coord d)) (f : Form d) :=
  (cluster Y).inf' (Finset.insert_nonempty _ _) (fun y => f y)

def breadth (Y : Finset (Coord d)) (f : Form d) := large Y f-small Y f

lemma endpoints (Y : Finset (Coord d)) (f : Form d) :
    small Y f ≤ 0 ∧ 0 ≤ large Y f := by
  have E : (0:Coord d) ∈ cluster Y := Finset.mem_insert_self _ _
  constructor
  · simpa only [map_zero] using! Finset.inf'_le (fun y => f y) E
  simpa only [map_zero] using! Finset.le_sup' (fun y => f y) E

def clear (Y : Finset (Coord d)) (x : Coord d) (f : Form d) : Set ℝ :=
  (Icc (f x + small Y f) (f x + large Y f))ᶜ

lemma clear_iff (Y : Finset (Coord d)) (x : Coord d) (f : Form d) (a : ℝ) :
    a ∈ clear Y x f ↔
      (∀ y ∈ cluster Y, a < f (x+y)) ∨ (∀ y ∈ cluster Y, f (x+y) < a) := by
  simp only [clear,mem_compl_iff,mem_Icc,not_and_or,not_le,map_add,small,large]
  rw [←sub_lt_iff_lt_add',Finset.lt_inf'_iff,←lt_sub_iff_add_lt',Finset.sup'_lt_iff]
  simp only [lt_sub_iff_add_lt',sub_lt_iff_lt_add']

variable (F : α → Form d) (a : α → ℝ)

def Joined (s : Finset α) (x : Coord d) (Y : Finset (Coord d)) :=
  ∃ t ∈ s.powerset, ∀ y ∈ cluster Y, x+y ∈ chamber F a s t

lemma joined_iff (s : Finset α) (x : Coord d) (Y : Finset (Coord d)) :
    Joined F a s x Y ↔ ∀ i ∈ s, a i ∈ clear Y x (F i) := by
  constructor
  · rintro ⟨t,_,g⟩ i hi
    rw [clear_iff]
    by_cases h : i ∈ t
    · exact Or.inl fun y q => by simpa only [side,ite_eq_left h] using! mem_iInter₂.mp (g y q) i hi
    exact Or.inr fun y q => by simpa only [side,ite_eq_right h] using! mem_iInter₂.mp (g y q) i hi
  intro h
  let t := s.filter fun i => a i < F i x
  refine ⟨t,Finset.mem_powerset.mpr (Finset.filter_subset _ _),fun y q => mem_iInter₂.mpr ?_⟩
  intro i hi
  have E : (0:Coord d) ∈ cluster Y := Finset.mem_insert_self _ _
  rcases (clear_iff _ _ _ _).mp (h i hi) with p|p
  · have K : i ∈ t := Finset.mem_filter.mpr ⟨hi,by simpa using p 0 E⟩
    rw [side,ite_eq_left K]
    exact p y q
  have K : i ∉ t := fun k => (not_lt_of_ge (by simpa using (p 0 E).le))
    (Finset.mem_filter.mp k).2
  rw [side,ite_eq_right K]
  exact p y q

lemma unique_sign {s t u : Finset α} (b : t ∈ s.powerset) (c : u ∈ s.powerset)
    {x : Coord d} (h : x ∈ chamber F a s t) (k : x ∈ chamber F a s u) : t = u := by
  ext i
  constructor
  · intro p
    have H := mem_iInter₂.mp h i (Finset.mem_powerset.mp b p)
    have K := mem_iInter₂.mp k i (Finset.mem_powerset.mp b p)
    by_contra q
    rw [side,ite_eq_left p] at H
    rw [side,ite_eq_right q] at K
    exact (not_lt_of_ge (le_of_lt (show a i < F i x from H))) K
  intro p
  have H := mem_iInter₂.mp h i (Finset.mem_powerset.mp c p)
  have K := mem_iInter₂.mp k i (Finset.mem_powerset.mp c p)
  by_contra q
  rw [side,ite_eq_left p] at K
  rw [side,ite_eq_right q] at H
  exact (not_lt_of_ge (le_of_lt (show a i < F i x from K))) H

end Arrangement
end KiwiLean.S0003
