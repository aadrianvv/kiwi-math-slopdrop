import KiwiLean.R418.PatchBankProof
import KiwiLean.R418.FrameBounds

/-! R418 Lemma 1 from the specified model-theoretic hypotheses, directly
for distinct local tuple or set representatives in the original group
action. No global-shuffle inequality, preassigned local type bound or
endpoint-limit hypothesis is included. This is not the full Cameron limit
theorem: the external structural theorems and later sections are separate. -/
namespace KiwiLean.R418

open Finset Filter
open scoped NNReal ENNReal Pointwise

variable {ι α : Type*} [LinearOrder ι] [Nonempty ι] [NoMinOrder ι] [NoMaxOrder ι]
    [Infinite α] {G : Subgroup (Equiv.Perm α)}

/-- The order/singleton inputs to the shuffle, factored to emphasize that
neither a counting estimate, nor the existence of the jointly encoded
configurations, is an assumption. -/
structure PatchSequence (G : Subgroup (Equiv.Perm α)) (I : ι ↪ α) where
  ind : OrbitIndiscernibleOn G I Set.univ ∅
  notSet : ∃ (n : ℕ) (w : Fin n ↪o ι), (∀ j, w j ∈ (Set.univ : Set ι)) ∧
      ∃ σ : Equiv.Perm (Fin n), ¬MatchOrbit G ∅ (I ∘ w) ((I ∘ w) ∘ σ)
  triviality : CofiniteIndiscernibleTriviality G I
  cut : ∀ x ∈ PersistentPatch G (I : ι → α), SplitProfile G (I : ι → α) x

/-- Labelled Lemma 1: a collection of distinct local tuple orbits is
bounded by the *global* labelled lower root rate with exact marker entropy. -/
theorem tuple_patch_estimate (I : ι ↪ α) (seq : PatchSequence G I) (D : Finset α)
    (out : ∀ x ∈ D, x ∉ PersistentPatch G (I : ι → α))
    (oligo : ∀ m : ℕ, Finite (TupleOrbits G α m)) {n t : ℕ} (hn : 0 < n)
    (rep : Fin t → Fin n ↪ α) (inside : ∀ a j, rep a j ∈ PersistentPatch G (I : ι → α))
    (apart : ∀ a c (g : G), (∀ x ∈ D, g • x = x) → (∀ j, g • rep a j = rep c j) → a = c)
    (finite : liminf (rootRate (tupleOrbitSeq G α)) atTop ≠ ⊤) :
    (t:ℝ)/(n.factorial:ℝ) ≤ markerEntropy n *
      ((liminf (rootRate (tupleOrbitSeq G α)) atTop).toNNReal : ℝ)^(n+1) := by
  classical
  let U := univ.biUnion (fun a => univ.map (rep a))
  have here (a : Fin t) (j : Fin n) : rep a j ∈ U :=
    mem_biUnion.mpr ⟨a,mem_univ _,mem_map_of_mem (rep a) (mem_univ j)⟩
  have per (x : α) (hx : x ∈ U) : x ∈ PersistentPatch G (I : ι → α) := by
    obtain ⟨a,_,hh⟩ := mem_biUnion.mp hx; obtain ⟨j,_,rfl⟩ := mem_map.mp hh; exact inside _ _
  have dis : Disjoint D U := disjoint_left.mpr (fun x hd hu => out x hd (per x hu))
  obtain ⟨E,hE⟩ := finite_exterior_deletion I seq.triviality D out
  obtain ⟨b,bank⟩ := construct_patch_transports I D U dis E hE seq.ind seq.notSet per (fun x => seq.cut _ (per _ x.property))
  apply tuple_patch_bound_of_frames oligo hn b t _ finite
  intro k hk
  obtain ⟨F,hD,off,offM,cut⟩ := bank k hk
  exact ⟨F.tupleFrame rep (fun a j => off _ (here a j)) (fun a j => offM _ (here a j))
    (fun a j => cut _ (here a j)) (by simpa only [hD] using apart)⟩

/-- Ordinary Lemma 1: the same permanent-pads construction counts
unlabelled local set orbits, with no factorial charge for marker order. -/
theorem set_patch_estimate [DecidableEq α] (I : ι ↪ α) (seq : PatchSequence G I) (D : Finset α)
    (out : ∀ x ∈ D, x ∉ PersistentPatch G (I : ι → α))
    (oligo : ∀ m : ℕ, Finite (SetOrbits G α m)) {n t : ℕ} (hn : 0 < n)
    (rep : Fin t → Set.powersetCard α n) (inside : ∀ a x, x ∈ (rep a).val → x ∈ PersistentPatch G (I : ι → α))
    (apart : ∀ a c (g : G), (∀ x ∈ D, g • x = x) → g • rep a = rep c → a = c)
    (finite : liminf (rootRate (setOrbitSeq G α)) atTop ≠ ⊤) :
    (t:ℝ) ≤ markerEntropy n * ((liminf (rootRate (setOrbitSeq G α)) atTop).toNNReal : ℝ)^(n+1) := by
  classical
  let U := univ.biUnion (fun a => (rep a).val)
  have here (a : Fin t) {x : α} (hx : x ∈ (rep a).val) : x ∈ U := mem_biUnion.mpr ⟨a,mem_univ _,hx⟩
  have per (x : α) (hx : x ∈ U) : x ∈ PersistentPatch G (I : ι → α) := by
    obtain ⟨a,_,hh⟩ := mem_biUnion.mp hx; exact inside _ _ hh
  have dis : Disjoint D U := disjoint_left.mpr (fun x hd hu => out x hd (per x hu))
  obtain ⟨E,hE⟩ := finite_exterior_deletion I seq.triviality D out
  obtain ⟨b,bank⟩ := construct_patch_transports I D U dis E hE seq.ind seq.notSet per (fun x => seq.cut _ (per _ x.property))
  apply set_patch_bound_of_frames oligo hn b t _ finite
  intro k hk
  obtain ⟨F,hD,off,offM,cut⟩ := bank k hk
  exact ⟨F.setFrame rep (fun a _ hh => off _ (here a hh)) (fun a _ hh => offM _ (here a hh))
    (fun a _ hh => cut _ (here a hh)) (by
      intro a c g fix move
      apply apart a c g (fun x hx=>fix x (hD.symm ▸ hx))
      apply Set.powersetCard.eq_iff_subset.mpr
      intro x hx
      change x ∈ g • (rep a).val at hx
      obtain ⟨y,hy,rfl⟩ := Finset.mem_smul_finset.mp hx
      rw [←move]
      exact Finset.smul_mem_smul_finset hy)⟩

#print axioms tuple_patch_estimate
#print axioms set_patch_estimate
end KiwiLean.R418
