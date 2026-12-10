import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod

/-! Evidence Press, preorder polytope release, next projects #2 (flag clause).
Lower elements 0,1,2 and upper elements 3,4,5 form the six-element crown. -/
namespace KiwiLean.Wave17_6
open Finset
abbrev V := Fin 6

def crownLE (x y : V) : Prop := x = y ∨
  (x.val < 3 ∧ 3 ≤ y.val ∧ (y.val % 3 = x.val ∨ y.val % 3 = (x.val+1)%3))

instance (x y : V) : Decidable (crownLE x y) := by unfold crownLE; infer_instance

@[instance_reducible] def crownOrder : PartialOrder V where
  le := crownLE
  lt x y := crownLE x y ∧ ¬ crownLE y x
  le_refl := by decide +kernel
  le_trans := by decide +kernel
  le_antisymm := by decide +kernel

abbrev Arrow := {p : V × V // p.1 ≠ p.2 ∧ crownLE p.1 p.2}
abbrev Face := Finset Arrow
def sources (M : Face) := M.image fun e => e.val.1
def targets (M : Face) := M.image fun e => e.val.2

-- Equality of each endpoint count with the edge count is injectivity on
-- each side. In the crown all sources are lower and all targets upper.
def Matching (M : Face) := (sources M).card = M.card ∧ (targets M).card = M.card
instance (M : Face) : Decidable (Matching M) := by unfold Matching; infer_instance

def SameEnds (M N : Face) := sources M = sources N ∧ targets M = targets N
instance (M N : Face) : Decidable (SameEnds M N) := by unfold SameEnds; infer_instance

/-- Select exactly one representative for each matchable pair of endpoint sets. -/
def Representatives (F : Finset Face) :=
  (∀ M ∈ F, Matching M) ∧ ∀ M : Face, Matching M → ∃! N : Face, N ∈ F ∧ SameEnds N M

/-- In a flag complex every finite clique of its one-skeleton is a face. -/
def Flag (F : Finset Face) := ∀ M : Face,
  (∀ x ∈ M, {x} ∈ F) →
  (∀ x ∈ M, ∀ y ∈ M, x ≠ y → {x,y} ∈ F) → M ∈ F

private def straight : Face := univ.filter fun e => e.val.2.val % 3 = e.val.1.val
private def shifted : Face := univ \ straight

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem short_unique : ∀ M N : Face, M.card ≤ 2 → Matching M → Matching N →
    SameEnds N M → N = M := by decide +kernel

private theorem forced {F : Finset Face} (hr : Representatives F) {M : Face}
    (hm : Matching M) (hc : M.card ≤ 2) : M ∈ F := by
  obtain ⟨N,⟨hn,he⟩,_⟩ := hr.2 M hm
  exact short_unique M N hc hm (hr.1 N hn) he ▸ hn

private theorem parts : Matching straight ∧ Matching shifted ∧ SameEnds shifted straight ∧
    straight ≠ shifted ∧ ∀ M : Face, (M = straight ∨ M = shifted) →
      (∀ x ∈ M, Matching {x}) ∧ (∀ x ∈ M, ∀ y ∈ M, Matching {x,y}) := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro M hm
  rcases hm with rfl | rfl <;> constructor <;> decide +kernel

/-- Already the crown on six elements admits no coherent choice yielding a flag complex. -/
theorem no_flag_representatives : ¬ ∃ F : Finset Face, Representatives F ∧ Flag F := by
  rintro ⟨F,hr,hf⟩
  obtain ⟨hs,_,he,hne,small⟩ := parts
  have full (M : Face) (h : M = straight ∨ M = shifted) : M ∈ F := by
    obtain ⟨one,two⟩ := small M h
    apply hf
    · exact fun x hx => forced hr (one x hx) (by simp)
    · intro x hx y hy hxy
      exact forced hr (two x hx y hy) (by simp [hxy])
  obtain ⟨w,_,hu⟩ := hr.2 straight hs
  have a := hu straight ⟨full straight (.inl rfl),rfl,rfl⟩
  have b := hu shifted ⟨full shifted (.inr rfl),he⟩
  exact hne (a.trans b.symm)

/-- Count endpoint pairs only once, including at the perfect-matching rank. -/
def gamma (j : ℕ) := ((univ.filter fun M : Face => M.card = j ∧ Matching M).image
  fun M => (sources M,targets M)).card

theorem crown_counts : gamma 0 = 1 ∧ gamma 1 = 6 ∧ gamma 2 = 9 ∧ gamma 3 = 1 := by
  decide +kernel

#print axioms crown_counts
#print axioms no_flag_representatives
end KiwiLean.Wave17_6
