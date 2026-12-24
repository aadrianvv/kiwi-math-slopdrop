import KiwiLean.P5d.WordScore
import KiwiLean.P5d.DiscreteBlocks

/-! A letter contributes an endpoint displacement and a point selected
inside it. Single steps use a trivial mark; continuous intervals use a
mark in the closed unit interval. -/
namespace KiwiLean.P5d
open Finset MeasureTheory
open scoped Classical
noncomputable section

variable {E T : Type} {d n k m : ℕ}

structure Alphabet (E T : Type) (d : ℕ) where
  exit : E → VectorD d
  value : E → T → VectorD d

namespace Alphabet

variable (A : Alphabet E T d) (R : VectorD d → VectorD d → Prop)

def point (x : ℕ → E) (t : ℕ → T) (i : ℕ) :=
  walk (A.exit ∘ x) i + A.value (x i) (t i)

def accepts (x : ℕ → E) (s : Finset ℕ) :=
  ∃ t : ℕ → T, Chain R (A.point x t) s

def score (n : ℕ) (x : ℕ → E) := optimum (range n) (A.accepts R x)

theorem score_bound (n : ℕ) (x : ℕ → E) : A.score R n x ≤ n :=
  (optimum_le _ _).trans_eq (card_range _)

theorem point_shift (x : ℕ → E) (t : ℕ → T) (k i : ℕ) :
    A.point x t (k+i) = walk (A.exit ∘ x) k +
      A.point (shiftWord k x) (shiftWord k t) i := by
  unfold point walk
  rw [sum_range_add,add_assoc]
  rfl

theorem point_congr {x y : ℕ → E} (he : ∀ i < n, x i = y i)
    (t : ℕ → T) {i : ℕ} (hi : i < n) :
    A.point x t i = A.point y t i := by
  unfold point walk
  rw [he i hi]
  apply congrArg (· + A.value (y i) (t i))
  refine sum_congr rfl (fun j hj ↦ ?_)
  exact congrArg A.exit (he j ((mem_range.mp hj).trans hi))

variable [Nonempty T]

theorem attained (n : ℕ) (x : ℕ → E) :
    ∃ s : Finset ℕ, s ⊆ range n ∧ A.accepts R x s ∧ s.card = A.score R n x :=
  optimum_attained _ _ ⟨Classical.arbitrary _,by simp [Chain]⟩

theorem score_mono (h : k ≤ m) (x : ℕ → E) : A.score R k x ≤ A.score R m x := by
  obtain ⟨s,hs,hh,he⟩ := A.attained R k x
  exact he.ge.trans (le_optimum (hs.trans (range_mono h)) hh)

private theorem score_le_of_eq {x y : ℕ → E} (h : ∀ i < n, x i = y i) :
    A.score R n x ≤ A.score R n y := by
  obtain ⟨s,hs,⟨t,ht⟩,he⟩ := A.attained R n x
  rw [← he]
  refine le_optimum (P := A.accepts R y) hs ⟨t,?_⟩
  intro i hi j hj hij
  rw [← A.point_congr h t (mem_range.mp (hs hi)),← A.point_congr h t (mem_range.mp (hs hj))]
  exact ht i hi j hj hij

theorem score_congr {x y : ℕ → E} (h : ∀ i < n, x i = y i) :
    A.score R n x = A.score R n y :=
  (A.score_le_of_eq R h).antisymm (A.score_le_of_eq R (fun i hi ↦ (h i hi).symm))

theorem score_split (hR : ∀ z x y, R (z+x) (z+y) → R x y)
    (k m : ℕ) (x : ℕ → E) :
    A.score R (k+m) x ≤ A.score R k x + A.score R m (shiftWord k x) := by
  obtain ⟨s,hs,⟨t,ht⟩,he⟩ := A.attained R (k+m) x
  rw [← he,← card_filter_add_card_filter_not (s := s) (· < k)]
  apply Nat.add_le_add
  · have hsub : s.filter (· < k) ⊆ range k :=
      fun _ hi ↦ mem_range.mpr (mem_filter.mp hi).2
    exact le_optimum hsub (show A.accepts R x _ from
      ⟨t,fun i hi j hj hij ↦ ht i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 hij⟩)
  · let r := s.filter (fun i ↦ ¬i < k)
    have hr (i : ℕ) (hi : i ∈ r) : i ∈ s ∧ k ≤ i ∧ i < k+m :=
      ⟨(mem_filter.mp hi).1,le_of_not_gt (mem_filter.mp hi).2,
        mem_range.mp (hs (mem_filter.mp hi).1)⟩
    have hinj : Set.InjOn (fun i ↦ i-k) (r : Set ℕ) := by
      intro i hi j hj hij
      have h₁ := hr i hi
      have h₂ := hr j hj
      change i-k = j-k at hij
      omega
    rw [← card_image_of_injOn hinj]
    have hsub : r.image (fun i ↦ i-k) ⊆ range m := by
      intro i hi
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
      have := hr a ha
      exact mem_range.mpr (by omega)
    refine le_optimum hsub (show A.accepts R (shiftWord k x) _ from ⟨shiftWord k t,?_⟩)
    intro i hi j hj hij
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hj
    have h₁ := hr a ha
    have h₂ := hr b hb
    apply hR (walk (A.exit ∘ x) k)
    rw [← A.point_shift,← A.point_shift,Nat.add_sub_of_le h₁.2.1,Nat.add_sub_of_le h₂.2.1]
    exact ht a h₁.1 b h₂.1 (by omega)

theorem wordScore [MeasurableSpace E]
    (hR : ∀ z x y, R (z+x) (z+y) → R x y)
    (hm : ∀ s, MeasurableSet {x | A.accepts R x s}) :
    WordScore (A.score R) where
  start x := Nat.eq_zero_of_le_zero (A.score_bound R 0 x)
  mono h x := A.score_mono R h x
  step i x := (A.score_split R hR i 1 x).trans
    (Nat.add_le_add le_rfl (A.score_bound R 1 _))
  locality h := A.score_congr R h
  split := A.score_split R hR
  measurable n u := by
    let U := (range n).powerset.filter (fun s ↦ u ≤ s.card)
    have he : {x | u ≤ A.score R n x} = ⋃ s ∈ U, {x | A.accepts R x s} := by
      ext x
      simp only [Set.mem_ofPred_eq,Set.mem_iUnion,exists_prop]
      constructor
      · intro hu
        obtain ⟨s,hs,hh,hs'⟩ := A.attained R n x
        exact ⟨s,mem_filter.mpr ⟨mem_powerset.mpr hs,hs'.symm ▸ hu⟩,hh⟩
      · rintro ⟨s,hs,hh⟩
        obtain ⟨hs,hu⟩ := mem_filter.mp hs
        exact hu.trans (le_optimum (mem_powerset.mp hs) hh)
    rw [he]
    exact U.measurableSet_biUnion (fun s _ ↦ hm s)
end Alphabet

#print axioms Alphabet.wordScore
end
end KiwiLean.P5d
