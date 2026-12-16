import KiwiLean.R412.GuardTape

/-!
# R412: the minimum measured expansion over all terminal guesses

Each guess can have its own payload type, compiled via a tag.
Pending is distinct from a terminal rejection. No guess that is
still waiting ever allows an answer to be compared prematurely.
-/

set_option autoImplicit false
namespace KiwiLean.R412.PrivateGrid.Arena

variable {I A : Type*}

abbrev Offer (A : Type*) := A × ℚ

def cheaper : Option (Offer A) → Option (Offer A) → Option (Offer A)
  | none, b => b
  | some a, none => some a
  | some a, some b => if a.2 ≤ b.2 then some a else some b

def merge (a b : Guarded (Offer A)) : Guarded (Offer A) :=
  a.bind fun x => b.map (cheaper x)

def select (s : I → Guarded (Offer A)) : List I → Guarded (Offer A)
  | [] => some none
  | i::l => merge (s i) (select s l)

private theorem in_head (P : I → Prop) (i : I) (l : List I) :
    (∃ j ∈ i::l, P j) ↔ P i ∨ ∃ j ∈ l, P j := by
  simp [List.mem_cons,or_and_right,exists_or]

theorem pending (s : I → Guarded (Offer A)) (l : List I) :
    select s l = none ↔ ∃ i ∈ l, s i = none := by
  induction l with
  | nil => simp [select]
  | cons i l ih =>
    rw [select,in_head,← ih,merge]
    cases s i <;> simp

theorem origin (s : I → Guarded (Offer A)) (l : List I) {a : Offer A}
    (h : select s l = some (some a)) : ∃ i ∈ l, s i = some (some a) := by
  induction l with
  | nil => simp [select] at h
  | cons i l ih =>
    obtain ⟨x,hx,he⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y,hy,hc⟩ := Option.map_eq_some_iff.mp he
    rw [in_head]
    have hh : x = some a ∨ y = some a := by
      cases x <;> cases y <;> simp only [cheaper] at hc
      · contradiction
      · exact .inr hc
      · exact .inl hc
      split at hc
      · exact .inl hc
      exact .inr hc
    rcases hh with ha|ha
    · exact .inl (hx.trans (congrArg some ha))
    exact .inr (ih (hy.trans (congrArg some ha)))

theorem cheaper_le (a : Offer A) (b c : Option (Offer A)) (h : b = some a ∨ c = some a) :
    ∃ z, cheaper b c = some z ∧ z.2 ≤ a.2 := by
  rcases h with rfl|rfl
  · cases c with
    | none => exact ⟨_,rfl,le_rfl⟩
    | some c =>
      rw [cheaper]
      split
      · exact ⟨_,rfl,le_rfl⟩
      next h => exact ⟨_,rfl,(lt_of_not_ge h).le⟩
  cases b with
  | none => exact ⟨_,rfl,le_rfl⟩
  | some b =>
    rw [cheaper]
    split
    · next h => exact ⟨_,rfl,h⟩
    exact ⟨_,rfl,le_rfl⟩

theorem selected_le (s : I → Guarded (Offer A)) {l : List I} {i : I} (hi : i ∈ l)
    {a : Offer A} (ha : s i = some (some a)) (h : select s l ≠ none) :
    ∃ z, select s l = some (some z) ∧ z.2 ≤ a.2 := by
  induction l with
  | nil => contradiction
  | cons j l ih =>
    obtain ⟨x,hx⟩ := Option.ne_none_iff_exists'.mp (show s j ≠ none from
      fun h₀ => h ((pending ..).mpr ⟨_,List.mem_cons_self,h₀⟩))
    have ht : select s l ≠ none := by
      intro hh
      obtain ⟨k,hk,h₀⟩ := (pending ..).mp hh
      exact h ((pending ..).mpr ⟨_,List.mem_cons_of_mem _ hk,h₀⟩)
    rw [select,merge,hx]
    rcases List.mem_cons.mp hi with rfl|hh
    · obtain ⟨y,hy⟩ := Option.ne_none_iff_exists'.mp ht
      obtain ⟨z,hz,hz'⟩ := cheaper_le a x y (.inl (Option.some.inj (hx.symm.trans ha)))
      exact ⟨z,by simp [hy,hz],hz'⟩
    obtain ⟨y,hy,hy'⟩ := ih hh ht
    obtain ⟨z,hz,hz'⟩ := cheaper_le y x (some y) (.inr rfl)
    exact ⟨z,by simp [hy,hz],hz'.trans hy'⟩

#print axioms pending
#print axioms origin
#print axioms selected_le
end KiwiLean.R412.PrivateGrid.Arena
