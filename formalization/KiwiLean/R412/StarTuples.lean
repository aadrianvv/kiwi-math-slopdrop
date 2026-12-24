import KiwiLean.R412.DyadicCharge

/-!
# R412 §7: from padding witnesses to the weighted tuple test

For each active position, choose a slot for its own set of predecessor
vertices. Only points that can actually be assigned need such a slot.
The choice is made once for the full, unconditioned grid, not anew at
each successful draw.
-/

set_option autoImplicit false
open Finset Function
open scoped Classical
noncomputable section

namespace KiwiLean.R412.SplitTree
open Tuples PrivateGrid

variable {V E J Ω X : Type*} [Fintype E] {m n : ℕ}
  (T : SplitTree V E) (o : V) (leaf : J → V) (e : E) (a b : J)
  (z : X → (Ω → Fin m) → E → ℝ) (bin : ℝ → Set ℝ)
  (R : (Ω → Fin m) → X → X → Prop)

/-- At a given draw the relation chooses points in a common bin of the
fixed assignment. It may make any deterministic choices in ties. -/
def follows : Prop :=
  ∀ σ x y, R σ x y → ∃ t,
    T.assigned o leaf e a b (z x σ) {t} ∧ T.assigned o leaf e a b (z y σ) (bin t)

theorem follows_common (hn : 0 < n) (hsep : T.side e (leaf a) ≠ T.side e (leaf b))
    (hf : T.follows o leaf e a b z bin R) {σ : Ω → Fin m} {x : X} {v : Fin n → X}
    (h : ∀ i, R σ x (v i)) :
    T.inCommonBin o leaf e a b univ (z x) (fun i => z (v i)) bin σ := by
  let t := T.prediction leaf e a b (T.radii o leaf (z x σ))
  have hi (i : Fin n) : T.assigned o leaf e a b (z x σ) {t} ∧
      T.assigned o leaf e a b (z (v i) σ) (bin t) := by
    obtain ⟨u,hu,hu'⟩ := hf _ _ _ (h i)
    have he : t = u := T.assigned_prediction o leaf e a b hsep hu
    rw [he]
    exact ⟨hu,hu'⟩
  exact ⟨t,(hi ⟨0,hn⟩).1,fun i _ => (hi i).2⟩

variable [DecidableEq Ω] (d : X → X → ℝ) (aux : Finset X)

/-- Private slot chosen from a padded cell, for all nontrivial distances.
Its update cannot change earlier scores. The radius uses every auxiliary
vertex in addition to the set S of earlier points. -/
def padded (K r : ℝ) : Prop :=
  ∀ (S : Finset X), S.Nonempty → ∀ x, 40*K*r < nearest d aux S x →
    (∃ σ D, T.assigned o leaf e a b (z x σ) D) →
    ∃ slot : Ω, privateDraw e (z x) slot K (nearest d aux S x) ∧
      ∀ y ∈ S, ∀ σ j, z y (update σ slot j) = z y σ

variable [Fintype Ω] [Nonempty Ω]

theorem assignment_tuple_bound (hm : 0 < m) (hn : 0 < n) {K r : ℝ}
    (hK : 0 ≤ K) (hr : 0 ≤ r) (hsep : T.side e (leaf a) ≠ T.side e (leaf b))
    (hbin : ∀ x, ∀ u ∈ bin x, ∀ v ∈ bin x, |u-v| ≤ r)
    (hf : T.follows o leaf e a b z bin R)
    (hgrid : ∀ x y, d x y ≤ 24*K*m*r)
    (hp : T.padded o leaf e a b z d aux K r) :
    TupleBound R (fun S x => factor K r (nearest d aux S x)) n := by
  intro x v
  let S (i : Fin n) := history {x} v i
  have hx (i : Fin n) : x ∈ S i := mem_union_left _ (mem_singleton_self _)
  have hn' (i : Fin n) : (S i).Nonempty := ⟨_,hx i⟩
  let D (i : Fin n) := nearest d aux (S i) (v i)
  by_cases he : ∃ σ, ∀ i, R σ x (v i)
  case neg =>
    have hh (σ) : ¬ ∀ i, R σ x (v i) := fun h => he ⟨σ,h⟩
    simp only [mass,hh,filter_false,card_empty,Nat.cast_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (prod_nonneg fun _ _ => factor_nonneg hK hr)
  obtain ⟨σ₀,hσ₀⟩ := he
  have hslots (i : Fin n) : ∃ t : Ω, 40*K*r < D i →
      privateDraw e (z (v i)) t K (D i) ∧ ∀ y ∈ S i, ∀ σ j, z y (update σ t j) = z y σ := by
    by_cases h : 40*K*r < D i
    · obtain ⟨_,_,hi⟩ := hf _ _ _ (hσ₀ i)
      obtain ⟨t,ht⟩ := hp (S i) (hn' i) (v i) h ⟨_,_,hi⟩
      exact ⟨t,fun _ => ht⟩
    exact ⟨Classical.arbitrary Ω,fun hh => False.elim (h hh)⟩
  choose slot hslot using hslots
  have hD (i : Fin n) : D i ≤ 24*K*m*r := by
    have hh : (S i ∪ aux).Nonempty := (hn' i).mono subset_union_left
    unfold D nearest
    rw [dite_eq_left hh]
    obtain ⟨y,_,hy⟩ := mem_image.mp (min'_mem _ (hh.image (d (v i))))
    rw [← hy]
    exact hgrid _ _
  refine (mass_mono (fun _ h => T.follows_common o leaf e a b z bin R hn hsep hf h)).trans ?_
  exact T.assignment_bin_count o leaf e a b univ (z x) (fun i => z (v i)) bin
    hm hK hr hsep hbin D slot (fun i _ => hD i)
    (fun i _ hi => (hslot i hi).2 x (hx i))
    (fun i _ k _ hk hik => (hslot k hk).2 (v i)
      (mem_union_right _ (mem_image_of_mem _ (mem_Iio.mpr hik))))
    (fun _ i _ hi => (hslot i hi).1)

end KiwiLean.R412.SplitTree
