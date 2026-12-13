import KiwiLean.P6b.ExactSlots

/-! Compress the slots occupied by two labels and overwrite just this
subword. The involutive swap of subwords proves uniform projection. -/
namespace KiwiLean.P6b.Exact
open Finset
noncomputable section

section Rank
variable {X : Type} [LinearOrder X]

def before (P : Finset X) (x : X) := (P.filter (· < x)).card

theorem before_lt {P : Finset X} {x : X} (hx : x ∈ P) : before P x < P.card := by
  refine card_lt_card ⟨filter_subset _ _,fun h ↦ ?_⟩
  exact lt_irrefl x (mem_filter.mp (h hx)).2

theorem before_strict (P : Finset X) : StrictMonoOn (before P) (↑P : Set X) := by
  intro x hx y _ hxy
  apply card_lt_card
  constructor
  · intro z hz
    obtain ⟨h,h'⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨h,h'.trans hxy⟩
  · intro h
    exact lt_irrefl x (mem_filter.mp (h (mem_filter.mpr ⟨hx,hxy⟩))).2

theorem before_image (P : Finset X) : P.image (before P) = range P.card := by
  apply eq_of_subset_of_card_le
  · intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    exact mem_range.mpr (before_lt hx)
  rw [card_range,card_image_of_injOn (before_strict P).injOn]

end Rank

variable {X I : Type} [Fintype X] [LinearOrder X] [DecidableEq I]

def letter (w : X → I) (a : I) := univ.filter (fun x ↦ w x = a)
def joint (w : X → I) (a b : I) := letter w a ∪ letter w b
def projection (w : X → I) (a b : I) :=
  (letter w a).image (before (joint w a b))
def overwrite (w : X → I) (a b : I) (R : Finset ℕ) (x : X) :=
  if x ∈ joint w a b then if before (joint w a b) x ∈ R then a else b else w x

variable {w : X → I} {a b c : I} {x : X}

omit [LinearOrder X] in
theorem mem_letter : x ∈ letter w a ↔ w x = a := by
  simp only [letter,mem_filter,mem_univ,true_and]

theorem mem_joint : x ∈ joint w a b ↔ w x = a ∨ w x = b := by
  rw [joint,mem_union,mem_letter,mem_letter]

theorem card_joint (w : X → I) (h : a ≠ b) :
    (joint w a b).card = (letter w a).card + (letter w b).card := by
  apply card_union_of_disjoint
  exact disjoint_left.mpr fun _ hx hy ↦ h ((mem_letter.mp hx).symm.trans (mem_letter.mp hy))

theorem card_projection (w : X → I) (a b : I) :
    (projection w a b).card = (letter w a).card := by
  apply card_image_of_injOn
  intro x hx y hy he
  exact (before_strict (joint w a b)).injOn (mem_union_left _ hx) (mem_union_left _ hy) he

theorem projection_at (hx : x ∈ joint w a b) :
    before (joint w a b) x ∈ projection w a b ↔ w x = a := by
  constructor
  · intro h
    obtain ⟨y,hy,hy'⟩ := mem_image.mp h
    have he := (before_strict (joint w a b)).injOn (mem_union_left _ hy) hx hy'
    exact he ▸ mem_letter.mp hy
  · exact fun h ↦ mem_image_of_mem _ (mem_letter.mpr h)

theorem joint_overwrite (w : X → I) (a b : I) (R : Finset ℕ) :
    joint (overwrite w a b R) a b = joint w a b := by
  ext x
  rw [mem_joint (w := overwrite w a b R),overwrite]
  split
  · rename_i h
    split <;> simp [h]
  · exact mem_joint.symm

theorem projection_overwrite (w : X → I) (hab : a ≠ b) {R : Finset ℕ}
    (hR : R ⊆ range (joint w a b).card) :
    projection (overwrite w a b R) a b = R := by
  unfold projection
  rw [joint_overwrite]
  ext n
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    have h' : x ∈ joint (overwrite w a b R) a b := mem_union_left _ hx
    rw [joint_overwrite] at h'
    have h₀ := mem_letter.mp hx
    unfold overwrite at h₀
    split at h₀
    · split at h₀
      · assumption
      · exact (hab h₀.symm).elim
    · contradiction
  · intro hn
    have ht := hR hn
    rw [← before_image] at ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    exact mem_image_of_mem _ (mem_letter.mpr (by simp [overwrite,hx,hn]))

theorem overwrite_twice (w : X → I) (a b : I) (R : Finset ℕ) :
    overwrite (overwrite w a b R) a b (projection w a b) = w := by
  funext x
  rw [overwrite,joint_overwrite]
  by_cases hx : x ∈ joint w a b
  · rw [ite_eq_left hx]
    split
    · rename_i h
      exact ((projection_at hx).mp h).symm
    · rename_i h
      exact ((mem_joint.mp hx).resolve_left (fun h' ↦ h ((projection_at hx).mpr h'))).symm
  · simp [overwrite,hx]

theorem outside_overwrite (w : X → I) (ha : c ≠ a) (hb : c ≠ b) (R : Finset ℕ) :
    letter (overwrite w a b R) c = letter w c := by
  ext x
  rw [mem_letter,mem_letter,overwrite]
  split
  · rename_i hx
    have hh : w x ≠ c := by
      rcases mem_joint.mp hx with h|h
      · exact fun he ↦ ha (he.symm.trans h)
      · exact fun he ↦ hb (he.symm.trans h)
    split <;> simp [hh,ha.symm,hb.symm]
  · rfl

variable [Fintype I] {m : I → ℕ}

def words (X : Type) [Fintype X] [LinearOrder X] (m : I → ℕ) : Finset (X → I) :=
  univ.filter fun w ↦ ∀ a, (letter w a).card = m a

theorem mem_words : w ∈ words X m ↔ ∀ a, (letter w a).card = m a := by
  simp only [words,mem_filter,mem_univ,true_and]

theorem proj_word (hab : a ≠ b) (hw : w ∈ words X m) :
    projection w a b ∈ shuffles (m a) (m b) := by
  have hh := mem_words.mp hw
  refine mem_shuffles.mpr ⟨?_,(card_projection w a b).trans (hh a)⟩
  intro n hn
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hn
  rw [mem_range,← hh a,← hh b,← card_joint w hab]
  exact before_lt (mem_union_left _ hx)

theorem replace_word (hab : a ≠ b) (hw : w ∈ words X m)
    {R : Finset ℕ} (hR : R ∈ shuffles (m a) (m b)) :
    overwrite w a b R ∈ words X m ∧ projection (overwrite w a b R) a b = R := by
  obtain ⟨hs,hc⟩ := mem_shuffles.mp hR
  have hh := mem_words.mp hw
  have he := projection_overwrite w hab (R := R)
    (by rw [card_joint w hab,hh a,hh b]; exact hs)
  have ha : (letter (overwrite w a b R) a).card = m a := by
    rw [← card_projection _ a b,he,hc]
  refine ⟨mem_words.mpr (fun c ↦ ?_),he⟩
  by_cases h : c = a
  · exact h ▸ ha
  by_cases h' : c = b
  · subst c
    have h₁ := card_joint (overwrite w a b R) hab
    rw [joint_overwrite,card_joint w hab,hh a,hh b,ha] at h₁
    exact (Nat.add_left_cancel h₁).symm
  · rw [outside_overwrite w h h',hh c]

def observed (X : Type) [Fintype X] [LinearOrder X] (m : I → ℕ)
    (a b : I) (A : Finset (Finset ℕ)) :=
  (words X m).filter fun w ↦ projection w a b ∈ A

/-- Swap the designated pair's subword with an arbitrary two-letter
shuffle. No independence of different restrictions is required. -/
theorem uniform_slots (X : Type) [Fintype X] [LinearOrder X] (hab : a ≠ b)
    {A : Finset (Finset ℕ)} (hA : A ⊆ shuffles (m a) (m b)) :
    (observed X m a b A).card * (shuffles (m a) (m b)).card =
    (words X m).card * A.card := by
  let f (z : (X → I) × Finset ℕ) :=
    (overwrite z.1 a b z.2, projection z.1 a b)
  have invol {z : (X → I) × Finset ℕ} (hw : z.1 ∈ words X m)
      (hz : z.2 ∈ shuffles (m a) (m b)) : f (f z) = z := by
    exact Prod.ext (overwrite_twice z.1 a b z.2) (replace_word hab hw hz).2
  rw [← card_product,← card_product]
  refine card_bij (fun z _ ↦ f z) ?_ ?_ ?_
  · intro z hz
    obtain ⟨hw,hr⟩ := mem_product.mp hz
    obtain ⟨hw',ha⟩ := mem_filter.mp hw
    exact mem_product.mpr ⟨(replace_word hab hw' hr).1,ha⟩
  · intro z hz u hu he
    obtain ⟨hw,hr⟩ := mem_product.mp hz
    obtain ⟨hw',hr'⟩ := mem_product.mp hu
    exact (invol (z := z) (mem_filter.mp hw).1 hr).symm.trans
      ((congrArg f he).trans (invol (z := u) (mem_filter.mp hw').1 hr'))
  · intro z hz
    obtain ⟨hw,hr⟩ := mem_product.mp hz
    obtain ⟨hw',he⟩ := replace_word hab hw (hA hr)
    exact ⟨f z,mem_product.mpr ⟨mem_filter.mpr ⟨hw',he.symm ▸ hr⟩,proj_word hab hw⟩,
      invol hw (hA hr)⟩

#print axioms before_strict
#print axioms replace_word
#print axioms uniform_slots
end
end KiwiLean.P6b.Exact
