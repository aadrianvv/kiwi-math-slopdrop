import KiwiLean.R418.FinitePalette
import KiwiLean.R052.Ramsey
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Finset.Lattice.Fold

/-! R418 Lemma 3: Ramsey thinning by the types over the *whole* exterior.
Uses the repository's existing simultaneous-arity finite Ramsey theorem
(R052), not an assumed indiscernible subsequence. -/
namespace KiwiLean.R418
open Finset
variable {α ι : Type*} [LinearOrder ι]

/-- Every two increasing lists of a fixed length in the indicated index
set are matched by an automorphism fixing the finite parameters. -/
def OrbitIndiscernibleOn (G : Subgroup (Equiv.Perm α)) (I : ι → α)
    (J : Set ι) (D : Finset α) : Prop :=
  ∀ n (p q : Fin n ↪o ι), (∀ j, p j ∈ J) → (∀ j, q j ∈ J) →
    MatchOrbit G D (I ∘ p) (I ∘ q)

/-- Membership in the persistent patch is literal: deleting any finite set
of indices still leaves a pair of finite increasing lists which cannot be
matched over the point. -/
def PersistentPatch (G : Subgroup (Equiv.Perm α)) (I : ι → α) : Set α :=
  {y | ∀ E : Finset ι, ¬ OrbitIndiscernibleOn G I (↑E : Set ι)ᶜ {y}}

/-- The domain of an increasing finite index list. -/
def indexBlock {n : ℕ} (p : Fin n ↪o ι) : Finset ι := univ.map p.toEmbedding

@[simp] theorem indexBlock_card {n : ℕ} (p : Fin n ↪o ι) : (indexBlock p).card = n := by
  simp [indexBlock]

theorem indexBlock_mem {n : ℕ} (p : Fin n ↪o ι) (j : Fin n) : p j ∈ indexBlock p :=
  mem_map.mpr ⟨j,mem_univ _,rfl⟩

theorem indexBlock_subset {n : ℕ} {p : Fin n ↪o ι} {J : Set ι}
    (h : ∀ j, p j ∈ J) : (↑(indexBlock p) : Set ι) ⊆ J := by
  intro i hi
  obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
  exact h j

private def patchTuple {n : ℕ} {T : Set α} (I : ι ↪ α) (p : Fin n ↪o ι)
    (ht : ∀ j, I (p j) ∈ T) : PatchTuples T n := ⟨p.toEmbedding.trans I, ht⟩

private noncomputable def colourAt (I : ι ↪ α) (T : Set α) (K : ℕ → ℕ)
    (c : ∀ n, PatchTuples T n → Fin (K n)) (n : ℕ) (s : Finset ι) : ℕ := by
  classical
  exact if h : s.card = n ∧ ∀ j ∈ s, I j ∈ T then
    (c n (patchTuple I (s.orderEmbOfFin h.1) (fun j => h.2 _ (s.orderEmbOfFin_mem h.1 j)))).val
  else 0

private lemma colourAt_indexBlock {n : ℕ} {T : Set α} {I : ι ↪ α} {K : ℕ → ℕ}
    (c : ∀ n, PatchTuples T n → Fin (K n)) (p : Fin n ↪o ι)
    (ht : ∀ j, I (p j) ∈ T) :
    colourAt I T K c (indexBlock p).card (indexBlock p) = (c n (patchTuple I p ht)).val := by
  classical
  rw [indexBlock_card]
  have h : (indexBlock p).card = n ∧ ∀ j ∈ indexBlock p, I j ∈ T :=
    ⟨indexBlock_card p, fun _ hj => indexBlock_subset (J := I ⁻¹' T) ht hj⟩
  rw [colourAt,dite_eq_left h]
  apply congrArg Fin.val
  apply congrArg (c n)
  apply Subtype.ext
  exact congrArg (fun (t : Fin n ↪o ι) => t.toEmbedding.trans I)
    (Finset.orderEmbOfFin_unique' h.1 (indexBlock_mem p)).symm

/-- An infinite supply of indices in T gives a finite list of *any requested
length* such that all equal-length increasing sublists have the same T-exterior
type. The palette bounds concern only finite parameter sets. -/
theorem exterior_homogeneous_list {G : Subgroup (Equiv.Perm α)} (I : ι ↪ α) (T : Set α)
    (K : ℕ → ℕ) (hK : ∀ n, PatchBound G T n (K n))
    {J : Set ι} (hJ : J.Infinite) (hT : ∀ j ∈ J, I j ∈ T) (m : ℕ) :
    ∃ H : Finset ι, (↑H : Set ι) ⊆ J ∧ H.card = m ∧
      ∀ D : Finset α, (∀ a ∈ D, a ∉ T) → OrbitIndiscernibleOn G I (↑H : Set ι) D := by
  classical
  choose c hc using fun n => patch_palette (hK n)
  let col (s : Finset ι) := colourAt I T K c s.card s
  let b := (Finset.range (m+1)).sup K
  obtain ⟨N,hN⟩ := KiwiLean.R052.uniform_ramsey ι b m m
  obtain ⟨V,hV,hVn⟩ := hJ.exists_subset_card_eq N
  obtain ⟨U,hU,hu,hmono⟩ := hN V hVn.ge col (by
    intro s _ hcard
    have le : K s.card ≤ b := Finset.le_sup (f := K) (Finset.mem_range.mpr (by omega))
    unfold col colourAt
    split
    · exact (Fin.isLt _).le.trans le
    · exact Nat.zero_le _)
  obtain ⟨H,hHU,hcard⟩ := Finset.exists_subset_card_eq hu
  have inside : (↑H : Set ι) ⊆ J := fun _ h => hV (hU (hHU h))
  refine ⟨H,inside,hcard,?_⟩
  intro D hD n p q hp hq
  have hpH : indexBlock p ⊆ H := indexBlock_subset hp
  have hqH : indexBlock q ⊆ H := indexBlock_subset hq
  have pn : n ≤ m := by simpa only [indexBlock_card,hcard] using card_le_card hpH
  have ep := hmono (indexBlock p) (hpH.trans hHU) (indexBlock q) (hqH.trans hHU)
    ((indexBlock_card p).trans (indexBlock_card q).symm) (by rwa [indexBlock_card])
  have pt := fun j => hT _ (inside (hp j))
  have qt := fun j => hT _ (inside (hq j))
  change colourAt I T K c _ _ = colourAt I T K c _ _ at ep
  rw [colourAt_indexBlock c p pt,colourAt_indexBlock c q qt] at ep
  exact ((hc n (patchTuple I p pt) (patchTuple I q qt)).mp (Fin.ext ep)) D hD

end KiwiLean.R418
