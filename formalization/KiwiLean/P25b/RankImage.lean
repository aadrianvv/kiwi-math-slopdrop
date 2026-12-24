import KiwiLean.P25b.RankPaths
import Mathlib.Algebra.Group.End
import Mathlib.Data.Set.Card

/-! R408 §4. Instantiate the rank normalization lemma on an infinite
product of finite transformation monoids. Compare ranks at every
arity. Counting the representatives below a given profile converts
this partial order into a numerical rank reflecting strict decreases. -/
noncomputable section
namespace KiwiLean.P25b.Normalize
open Finset
open scoped Classical
set_option autoImplicit false

abbrev Transfers (C : ℕ → Type*) := ∀ n, Function.End (C n)

namespace Transfers
variable {C : ℕ → Type*} [∀ n, Finite (C n)]
    {U : Type*} [Group U]

def profile (x : Transfers C) (n : ℕ) := (Set.range (x n)).ncard

omit [∀ n, Finite (C n)] in
theorem images (φ : U →* Transfers C) (x : Transfers C) (u : U) (n : ℕ) :
    Set.range ((x * φ u) n) = Set.range (x n) := by
  ext a
  constructor
  · rintro ⟨b,rfl⟩
    exact ⟨φ u n b,rfl⟩
  rintro ⟨b,rfl⟩
  refine ⟨φ u⁻¹ n b,?_⟩
  change (x * φ u * φ u⁻¹) n b = x n b
  rw [mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one]

theorem left (x y : Transfers C) : profile (x*y) ≤ profile x := by
  intro n
  exact Set.ncard_le_ncard (fun _ ⟨a,e⟩ => ⟨y n a,e⟩)

omit [∀ n, Finite (C n)] in
theorem composite (x y : Transfers C) (n : ℕ) :
    Set.range ((x*y) n) = x n '' Set.range (y n) := (Set.range_comp ..)

theorem right (x y : Transfers C) : profile (x*y) ≤ profile y := by
  intro n
  unfold profile
  rw [composite]
  exact Set.ncard_image_le

def below (D : Finset (Transfers C)) (x : Transfers C) :=
  D.filter fun z => profile z ≤ profile x

omit [∀ n, Finite (C n)] in
theorem mono (D : Finset (Transfers C)) {x y : Transfers C} (h : profile x ≤ profile y) :
    below D x ⊆ below D y := by
  intro z hz
  obtain ⟨a,b⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨a,b.trans h⟩

private def candidate (x z a : Transfers C) : Transfers C :=
  if h : ∃ q : Transfers C, x*q = z ∧ ∀ n, Set.range (q n) = Set.range (a n)
  then h.choose else 1

/-- Only one right factor can have the given image sets and give
the given composite without a rank loss. -/
theorem unique (x y a : Transfers C) (ha : ∀ n, Set.range (y n) = Set.range (a n))
    (eq : profile y ≤ profile (x*y)) : candidate x (x*y) a = y := by
  have h : ∃ q : Transfers C, x*q = x*y ∧ ∀ n, Set.range (q n) = Set.range (a n) :=
    ⟨y,rfl,ha⟩
  rw [candidate,dite_eq_left h]
  funext n b
  have inj : Set.InjOn (x n) (Set.range (y n)) := by
    refine Set.injOn_of_ncard_image_eq ?_
    rw [← composite]
    exact le_antisymm (right x y n) (eq n)
  apply inj
  · rw [ha,← h.choose_spec.2 n]
    exact Set.mem_range_self b
  · exact Set.mem_range_self b
  exact congrFun (congrFun h.choose_spec.1 n) b

def scale (φ : U →* Transfers C) (good : Transfers C → Prop)
    (D : Finset (Transfers C)) (orbits : ∀ x, good x → ∃ u, x * φ u ∈ D) :
    Scale (Transfers C) where
  good := good
  rank x := (below D x).card
  height := (below D 1).card
  top := rfl
  bound x _ := card_le_card (mono D (by simpa only [one_mul] using left (1 : Transfers C) x))
  left x y _ _ := card_le_card (mono D (left x y))
  right x y _ _ := card_le_card (mono D (right x y))
  fiber x z := D.image (candidate x z)
  recover := by
    intro x y gy rank
    obtain ⟨u,mem⟩ := orbits y gy
    have eq : profile (y * φ u) = profile y := by
      funext n
      simp only [profile,images]
    have same := eq_of_subset_of_card_le (mono D (right x y)) rank.ge
    have incl : y * φ u ∈ below D (x*y) := by
      rw [same]
      exact mem_filter.mpr ⟨mem,eq.le⟩
    exact mem_image.mpr ⟨_,mem,unique x y _ (fun n => (images φ y u n).symm)
      (eq.ge.trans (mem_filter.mp incl).2)⟩

#print axioms scale
end Transfers
end KiwiLean.P25b.Normalize
