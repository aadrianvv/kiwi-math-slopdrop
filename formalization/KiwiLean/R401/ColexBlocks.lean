module

public import KiwiLean.R401.ColexShadow

@[expose] public section

/-!
# R401: exact block sizes and the inverse numerical shadow bound

In a finite alphabet, the first M monomials at a degree form an initial
segment of one finite linear order. The capacity of an initial segment
of candidate largest divisors counts entire adjacent-degree blocks.
-/

namespace KiwiLean.R401.ColexShadow

open scoped BigOperators
open Monomial

noncomputable section

/-- Increasing enumeration of the finite colex order. -/
def enumeration (v k : ℕ) : Fin (Fintype.card (Monomial v k)) ≃o Monomial v k :=
  monoEquivOfFin _ rfl

def position {v k : ℕ} (w : Monomial v k) : ℕ := ((enumeration v k).symm w).val

/-- The first M monomials, or all monomials if M is greater than the finite alphabet allows. -/
def initialPrefix (v k M : ℕ) : Finset (Monomial v k) :=
  Finset.univ.filter fun w => position w < M

@[simp] theorem mem_initialPrefix {v k M : ℕ} (w : Monomial v k) :
    w ∈ initialPrefix v k M ↔ position w < M := by simp [initialPrefix]

theorem initialPrefix_lower (v k M : ℕ) :
    IsLowerSet (↑(initialPrefix v k M) : Set (Monomial v k)) := by
  intro b a hab hb
  change a ∈ initialPrefix v k M
  change b ∈ initialPrefix v k M at hb
  have rankLe : position a ≤ position b := (enumeration v k).symm.monotone hab
  exact (mem_initialPrefix a).mpr (rankLe.trans_lt ((mem_initialPrefix b).mp hb))

private def prefixEmbedding (v k : ℕ) {M : ℕ} (hM : M ≤ Fintype.card (Monomial v k)) :
    Fin M ↪ Monomial v k where
  toFun i := enumeration v k (Fin.castLE hM i)
  inj' := fun _ _ h => Fin.ext (congrArg (fun i : Fin (Fintype.card (Monomial v k)) => i.val)
    ((enumeration v k).injective h))

theorem card_initialPrefix {v k M : ℕ} (hM : M ≤ Fintype.card (Monomial v k)) :
    (initialPrefix v k M).card = M := by
  have asImage : initialPrefix v k M = Finset.univ.map (prefixEmbedding v k hM) := by
    ext w
    rw [mem_initialPrefix, Finset.mem_map]
    constructor
    · intro hw
      let i : Fin M := ⟨position w, hw⟩
      refine ⟨i, Finset.mem_univ _, ?_⟩
      change enumeration v k (Fin.castLE hM i) = w
      have hi : Fin.castLE hM i = (enumeration v k).symm w := Fin.ext rfl
      rw [hi, OrderIso.apply_symm_apply]
    · rintro ⟨i, _, rfl⟩
      change ((enumeration v k).symm (enumeration v k (Fin.castLE hM i))).val < M
      rw [OrderIso.symm_apply_apply]
      exact i.isLt
  simp [asImage]

/-- Largest-divisor fibers lying over an initial segment of candidate divisors. -/
def liftedBlocks {v r D : ℕ} (h : r ≤ D) (B : Finset (Monomial v r)) : Finset (Monomial v D) :=
  Finset.univ.filter fun w => largestFactors h w ∈ B

theorem mem_liftedBlocks {v r D : ℕ} (h : r ≤ D) (B : Finset (Monomial v r)) (w : Monomial v D) :
    w ∈ liftedBlocks h B ↔ largestFactors h w ∈ B := by simp [liftedBlocks]

theorem liftedBlocks_lower {v r D : ℕ} (h : r ≤ D) {B : Finset (Monomial v r)}
    (hB : IsLowerSet (B : Set (Monomial v r))) :
    IsLowerSet (↑(liftedBlocks h B) : Set (Monomial v D)) := by
  intro b a hab hb
  exact (mem_liftedBlocks h B a).mpr (hB (largestFactors_mono h hab) ((mem_liftedBlocks h B b).mp hb))

/-- The finite shadow, with the same divisor membership as lowerShadow. -/
def lowerShadowFinset {v D : ℕ} (r : ℕ) (A : Finset (Monomial v D)) : Finset (Monomial v r) := by
  classical
  exact Finset.univ.filter fun p => p ∈ lowerShadow r (A : Set (Monomial v D))

theorem mem_lowerShadowFinset {v r D : ℕ} (A : Finset (Monomial v D)) (p : Monomial v r) :
    p ∈ lowerShadowFinset r A ↔ p ∈ lowerShadow r (A : Set (Monomial v D)) := by
  classical
  simp [lowerShadowFinset]

theorem lowerShadowFinset_lower {v r D : ℕ} (h : r ≤ D) {A : Finset (Monomial v D)}
    (hA : IsLowerSet (A : Set (Monomial v D))) :
    IsLowerSet (↑(lowerShadowFinset r A) : Set (Monomial v r)) := by
  intro q p hpq hq
  exact (mem_lowerShadowFinset A p).mpr
    (lowerShadow_isLower h hA hpq ((mem_lowerShadowFinset A q).mp hq))

private theorem lowerFinset_subset_iff_card_le {α : Type*} [LinearOrder α]
    {A B : Finset α} (hA : IsLowerSet (A : Set α)) (hB : IsLowerSet (B : Set α)) :
    A ⊆ B ↔ A.card ≤ B.card := by
  constructor
  · exact Finset.card_le_card
  · intro hcard
    by_contra hn
    obtain ⟨a, haA, haB⟩ := Finset.not_subset.mp hn
    have hBA : B ⊆ A := by
      intro b hb
      have hba : b ≤ a := (lt_of_not_ge (fun hab => haB (hB hab hb))).le
      exact hA hba haA
    have strict : B ⊂ A := lt_of_le_not_ge hBA hn
    exact (not_lt_of_ge hcard) (Finset.card_lt_card strict)

theorem lowerShadowFinset_subset_iff {v r D : ℕ}
    (h : r ≤ D) (A : Finset (Monomial v D)) {B : Finset (Monomial v r)}
    (hB : IsLowerSet (B : Set (Monomial v r))) :
    lowerShadowFinset r A ⊆ B ↔ A ⊆ liftedBlocks h B := by
  constructor
  · intro hAB w hw
    exact (mem_liftedBlocks h B w).mpr (hAB ((mem_lowerShadowFinset A _).mpr
      ⟨w, hw, largestFactors_divides h w⟩))
  · intro hAB p hp
    obtain ⟨w, hw, hdiv⟩ := (mem_lowerShadowFinset A p).mp hp
    exact hB (le_largestFactors_of_factorDivides h hdiv) ((mem_liftedBlocks h B w).mp (hAB hw))

/-- Count all terms in the first s largest-divisor blocks. -/
def blockCapacity {v r D : ℕ} (h : r ≤ D) (s : ℕ) : ℕ :=
  (liftedBlocks h (initialPrefix v r s)).card

/-- The exact inverse shadow bound in terms of actual total block capacity. -/
theorem shadow_initialPrefix_card_le_iff {v r D M s : ℕ}
    (h : r ≤ D) (hM : M ≤ Fintype.card (Monomial v D)) (hs : s ≤ Fintype.card (Monomial v r)) :
    (lowerShadowFinset r (initialPrefix v D M)).card ≤ s ↔ M ≤ blockCapacity (v := v) h s := by
  let A := initialPrefix v D M
  let B := initialPrefix v r s
  have hA := initialPrefix_lower v D M
  have hB := initialPrefix_lower v r s
  calc
    _ ↔ (lowerShadowFinset r A).card ≤ B.card := by rw [show B.card = s from card_initialPrefix hs]
    _ ↔ lowerShadowFinset r A ⊆ B := (lowerFinset_subset_iff_card_le (lowerShadowFinset_lower h hA) hB).symm
    _ ↔ A ⊆ liftedBlocks h B := lowerShadowFinset_subset_iff h A hB
    _ ↔ A.card ≤ (liftedBlocks h B).card := lowerFinset_subset_iff_card_le hA (liftedBlocks_lower h hB)
    _ ↔ _ := by rw [show A.card = M from card_initialPrefix hM]; rfl

/-- The shadow size is the least number of initial blocks that can contain M terms.
This is the combinatorial threshold in R401 (2). -/
theorem shadow_initialPrefix_card_isLeast {v r D M : ℕ}
    (h : r ≤ D) (hM : M ≤ Fintype.card (Monomial v D)) :
    IsLeast {s : ℕ | M ≤ blockCapacity (v := v) h s} (lowerShadowFinset r (initialPrefix v D M)).card := by
  have hshadow : (lowerShadowFinset r (initialPrefix v D M)).card ≤ Fintype.card (Monomial v r) :=
    Finset.card_le_univ _
  refine ⟨(shadow_initialPrefix_card_le_iff h hM hshadow).mp le_rfl, ?_⟩
  intro s hcap
  by_cases hs : s ≤ Fintype.card (Monomial v r)
  · exact (shadow_initialPrefix_card_le_iff h hM hs).mpr hcap
  · exact hshadow.trans (Nat.le_of_lt (lt_of_not_ge hs))

namespace Monomial

variable {v k : ℕ}

/-- Drop the last (least) factor of a positive-degree monomial. -/
def dropLeast (w : Monomial v (k + 2)) : Monomial v (k + 1) :=
  largestFactors (Nat.le_succ (k + 1)) w

/-- The least factor of the nonempty word. -/
def leastFactor (u : Monomial v (k + 1)) : Fin (v + 1) := u.factor (Fin.last k)

abbrev DropFiber (u : Monomial v (k + 1)) := {w : Monomial v (k + 2) // dropLeast w = u}

def boundedLast (u : Monomial v (k + 1)) (i : Fin ((leastFactor u).val + 1)) :
    Fin (v + 1) :=
  ⟨i.val, i.isLt.trans_le (Nat.succ_le_of_lt (leastFactor u).isLt)⟩

theorem boundedLast_le (u : Monomial v (k + 1)) (i : Fin ((leastFactor u).val + 1))
    (p : Fin (k + 1)) : boundedLast u i ≤ u.factor p :=
  (show boundedLast u i ≤ leastFactor u from Nat.le_of_lt_succ i.isLt).trans
    (u.factor_antitone (Fin.le_last p))

def fiberFromLast (u : Monomial v (k + 1)) (i : Fin ((leastFactor u).val + 1)) : DropFiber u :=
  ⟨pad (Nat.le_succ (k + 1)) u (boundedLast u i) (boundedLast_le u i), largestFactors_pad _ _ _ _⟩

def lastFromFiber (u : Monomial v (k + 1)) (w : DropFiber u) : Fin ((leastFactor u).val + 1) := by
  refine ⟨(w.val.factor (Fin.last (k + 1))).val, Nat.lt_succ_of_le ?_⟩
  have monotoneLast := w.val.factor_antitone
    (Fin.le_last (Fin.castLE (Nat.le_succ (k + 1)) (Fin.last k)))
  have retainedLast := congrArg (fun z : Monomial v (k + 1) => z.factor (Fin.last k)) w.property
  exact monotoneLast.trans_eq retainedLast

/-- The adjacent-degree block over u has one element for each choice of a
last factor between y and the least factor already in u, inclusive. -/
def dropFiberEquiv (u : Monomial v (k + 1)) : DropFiber u ≃ Fin ((leastFactor u).val + 1) where
  toFun := lastFromFiber u
  invFun := fiberFromLast u
  left_inv := by
    intro w
    apply Subtype.ext
    apply Monomial.ext
    intro i
    by_cases hi : i.val < k + 1
    · simp only [fiberFromLast, factor_pad_below _ _ _ _ i hi]
      exact (congrArg (fun z : Monomial v (k + 1) => z.factor ⟨i.val, hi⟩) w.property).symm
    · have hlast : i = Fin.last (k + 1) := Fin.ext (by
        have hbound := i.isLt
        simp only [Fin.val_last]
        omega)
      subst i
      have hlastle : k + 1 ≤ (Fin.last (k + 1)).val := le_rfl
      simp only [fiberFromLast, factor_pad_above _ _ _ _ _ hlastle]
      rfl
  right_inv := by
    intro i
    apply Fin.ext
    show ((fiberFromLast u i).val.factor (Fin.last (k + 1))).val = i.val
    have hlastle : k + 1 ≤ (Fin.last (k + 1)).val := le_rfl
    simp only [fiberFromLast, factor_pad_above _ _ _ _ _ hlastle]
    rfl

theorem dropFiber_card (u : Monomial v (k + 1)) :
    Fintype.card (DropFiber u) = (leastFactor u).val + 1 :=
  (Fintype.card_congr (dropFiberEquiv u)).trans (Fintype.card_fin _)

end Monomial

/-- R401 §2's exact sum of consecutive block sizes. The +1 counts y, which
has index zero in this finite-alphabet model. -/
theorem adjacent_blockCapacity_eq_sum {v k s : ℕ} :
    blockCapacity (v := v) (Nat.le_succ (k + 1)) s =
      ∑ u ∈ initialPrefix v (k + 1) s, ((leastFactor u).val + 1) := by
  classical
  let B := initialPrefix v (k + 1) s
  let A := liftedBlocks (Nat.le_succ (k + 1)) B
  have partition := Finset.card_eq_sum_card_fiberwise
    (f := @dropLeast v k) (s := A) (t := B)
    (fun w hw => (mem_liftedBlocks _ B w).mp hw)
  change A.card = ∑ u ∈ B, ((leastFactor u).val + 1)
  rw [partition]
  apply Finset.sum_congr rfl
  intro u hu
  have fiberEq : A.filter (fun w => dropLeast w = u) =
      Finset.univ.filter (fun w => dropLeast w = u) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨And.right, fun heq => ⟨?_, heq⟩⟩
    exact (mem_liftedBlocks _ B w).mpr (by change dropLeast w ∈ B; simpa only [heq] using hu)
  rw [fiberEq, ← Fintype.card_subtype]
  exact dropFiber_card u

/-- Exact adjacent shadow threshold with the combinatorial growth function:
sum the least-index-plus-one sizes of the first s blocks. -/
theorem adjacent_shadow_isLeast_block_sum {v k M : ℕ}
    (hM : M ≤ Fintype.card (Monomial v (k + 2))) :
    IsLeast {s : ℕ | M ≤ ∑ u ∈ initialPrefix v (k + 1) s, ((leastFactor u).val + 1)}
      (lowerShadowFinset (k + 1) (initialPrefix v (k + 2) M)).card := by
  simpa only [adjacent_blockCapacity_eq_sum] using
    shadow_initialPrefix_card_isLeast (Nat.le_succ (k + 1)) hM

namespace Monomial

variable {v D : ℕ}

/-- Number of factors different from y. -/
def weight (w : Monomial v D) : ℕ :=
  (Finset.univ.filter fun i => w.factor i ≠ 0).card

private theorem indices_below_card {r : ℕ} (h : r ≤ D) :
    (Finset.univ.filter fun i : Fin D => i.val < r).card = r := by
  let e : {i : Fin D // i.val < r} ≃ Fin r :=
    { toFun := fun i => ⟨i.val.val, i.property⟩
      invFun := fun i => ⟨Fin.castLE h i, i.isLt⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.card_subtype]
  exact (Fintype.card_congr e).trans (Fintype.card_fin r)

theorem weight_le_iff_tail_zero {r : ℕ} (h : r ≤ D) (w : Monomial v D) :
    w.weight ≤ r ↔ ∀ i : Fin D, r ≤ i.val → w.factor i = 0 := by
  classical
  constructor
  · intro hw i hir
    by_contra hn
    have inclusion :
        (Finset.univ.filter fun j : Fin D => j.val < i.val + 1) ⊆
          Finset.univ.filter fun j => w.factor j ≠ 0 := by
      intro j hj
      have hji : j ≤ i := Nat.le_of_lt_succ (Finset.mem_filter.mp hj).2
      have hfactor := w.factor_antitone hji
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hjzero => ?_⟩
      rw [hjzero] at hfactor
      exact hn (le_antisymm hfactor (Fin.zero_le _))
    have impossible := Finset.card_le_card inclusion
    rw [indices_below_card (Nat.succ_le_of_lt i.isLt)] at impossible
    change i.val + 1 ≤ w.weight at impossible
    omega
  · intro ht
    have inclusion :
        (Finset.univ.filter fun i => w.factor i ≠ 0) ⊆
          Finset.univ.filter fun i : Fin D => i.val < r := by
      intro i hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_contra hn
      exact (Finset.mem_filter.mp hi).2 (ht i (Nat.le_of_not_gt hn))
    have bound := Finset.card_le_card inclusion
    rw [indices_below_card h] at bound
    exact bound

theorem padLargest_eq_iff_weight_le {r : ℕ} (h : r ≤ D) (w : Monomial v D) :
    padLeast h (largestFactors h w) = w ↔ w.weight ≤ r := by
  rw [weight_le_iff_tail_zero h]
  constructor
  · intro hw i hi
    rw [← hw, padLeast, factor_pad_above _ _ _ _ i hi]
  · intro tail
    apply Monomial.ext
    intro i
    by_cases hi : i.val < r
    · rw [padLeast, factor_pad_below _ _ _ _ i hi, factor_largestFactors]
      rfl
    · have hri := Nat.le_of_not_gt hi
      rw [padLeast, factor_pad_above _ _ _ _ i hri, tail i hri]

theorem weight_padLeast_le {r : ℕ} (h : r ≤ D) (p : Monomial v r) :
    (padLeast h p).weight ≤ r := by
  apply (padLargest_eq_iff_weight_le h _).mp
  rw [largestFactors_padLeast]

end Monomial

/-- R401 §5's y-padding correspondence as a bijection of actual finite sets. -/
def shadowEquivWeightSlice {v r D : ℕ} (h : r ≤ D) (A : Finset (Monomial v D))
    (hA : IsLowerSet (A : Set (Monomial v D))) :
    lowerShadowFinset r A ≃ A.filter (fun w => w.weight ≤ r) where
  toFun p := ⟨padLeast h p.val, Finset.mem_filter.mpr ⟨
    (mem_lowerShadow_iff_padLeast_mem h hA p.val).mp ((mem_lowerShadowFinset A p.val).mp p.property),
    weight_padLeast_le h p.val⟩⟩
  invFun w := ⟨largestFactors h w.val, (mem_lowerShadowFinset A _).mpr
    ((mem_lowerShadow_iff_padLeast_mem h hA _).mpr (by
      rw [(padLargest_eq_iff_weight_le h _).mpr (Finset.mem_filter.mp w.property).2]
      exact (Finset.mem_filter.mp w.property).1))⟩
  left_inv p := Subtype.ext (largestFactors_padLeast h p.val)
  right_inv w := Subtype.ext ((padLargest_eq_iff_weight_le h w.val).mpr (Finset.mem_filter.mp w.property).2)

/-- The shadow cardinality equals the sum of the weight counts through r,
which is exactly the combinatorial identity in R401 §5 (10). -/
theorem shadow_card_eq_sum_weight_counts {v r D : ℕ} (h : r ≤ D) (A : Finset (Monomial v D))
    (hA : IsLowerSet (A : Set (Monomial v D))) :
    (lowerShadowFinset r A).card =
      ∑ l ∈ Finset.range (r + 1), (A.filter fun w => w.weight = l).card := by
  classical
  have slice : (lowerShadowFinset r A).card = (A.filter (fun w => w.weight ≤ r)).card := by
    simpa only [Fintype.card_coe] using Fintype.card_congr (shadowEquivWeightSlice h A hA)
  let B := A.filter (fun w => w.weight ≤ r)
  have partition := Finset.card_eq_sum_card_fiberwise
    (f := @weight v D) (s := B) (t := Finset.range (r + 1))
    (fun w hw => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hw).2))
  rw [slice]
  change B.card = _
  rw [partition]
  apply Finset.sum_congr rfl
  intro l hl
  congr 1
  ext w
  simp only [B, Finset.mem_filter]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 ▸ Nat.le_of_lt_succ (Finset.mem_range.mp hl)⟩, h.2⟩⟩

end

end KiwiLean.R401.ColexShadow
