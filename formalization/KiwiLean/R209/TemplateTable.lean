import KiwiLean.R209.OrderProducts
import KiwiLean.R209.TemplateBlocks
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring

/-!
# R209: the sparse-coincidence table score

Section 4.3 reduces the score of two templates to the root bound for a
nonzero difference polynomial. This file supplies that counting step
and the exact score using the two proved order comparisons. Low-LCS
orders themselves are inputs, not constructed here.
-/

namespace KiwiLean.R209

open Polynomial

variable {p r b d : ℕ}

section Counting

variable [Fact r.Prime]

/-- Slots in which the affine indices given by two polynomials coincide. -/
noncomputable def coincidentSlots (b : ℕ) (f g : Polynomial (ZMod r)) : Finset (Fin b) := by
  classical
  exact Finset.univ.filter fun j => f.eval (j.val : ZMod r) = g.eval (j.val : ZMod r)

theorem mem_coincidentSlots {f g : Polynomial (ZMod r)} {j : Fin b} :
    j ∈ coincidentSlots b f g ↔ f.eval (j.val : ZMod r) = g.eval (j.val : ZMod r) := by
  classical
  simp [coincidentSlots]

/-- Each matching residue is a root of f-g, with at most ceil(b/r) possible
quotients. The injection records the quotient and the field residue. -/
theorem coincidentSlots_card_le (f g : Polynomial (ZMod r)) (different : f ≠ g)
    (degreeF : f.natDegree ≤ d) (degreeG : g.natDegree ≤ d) :
    (coincidentSlots b f g).card ≤ ((b + r - 1) / r) * d := by
  classical
  have positive : 0 < r := (Fact.out : r.Prime).pos
  let difference := f - g
  let residues := difference.roots.toFinset
  have nonzero : difference ≠ 0 := sub_ne_zero.mpr different
  have rootsSmall : residues.card ≤ d :=
    calc
      residues.card ≤ difference.roots.card := Multiset.toFinset_card_le _
      _ ≤ difference.natDegree := Polynomial.card_roots' _
      _ ≤ d := (Polynomial.natDegree_sub_le f g).trans (max_le degreeF degreeG)
  let encode (j : Fin b) : ℕ × ZMod r := (j.val / r, (j.val : ZMod r))
  let quotients := Finset.range ((b + r - 1) / r)
  calc
    (coincidentSlots b f g).card ≤ (quotients.product residues).card := by
      apply Finset.card_le_card_of_injOn encode
      · intro j hj
        apply Finset.mem_product.2
        constructor
        · apply Finset.mem_range.2
          have previous := Nat.div_mul_le_self j.val r
          have step : (j.val / r + 1) * r ≤ b + r - 1 := by
            rw [Nat.add_mul, Nat.one_mul]
            have := j.isLt
            omega
          exact (Nat.le_div_iff_mul_le positive).2 step
        · apply Multiset.mem_toFinset.2
          apply (Polynomial.mem_roots nonzero).2
          change (f - g).eval (j.val : ZMod r) = 0
          rw [Polynomial.eval_sub, sub_eq_zero]
          exact mem_coincidentSlots.1 hj
      · intro j _ k _ same
        have quotientEq : j.val / r = k.val / r := congrArg Prod.fst same
        have residueEq : j.val % r = k.val % r := by
          simpa only [encode, ZMod.val_natCast] using congrArg (fun z : ℕ × ZMod r => z.2.val) same
        apply Fin.ext
        calc
          j.val = j.val % r + r * (j.val / r) := (Nat.mod_add_div _ _).symm
          _ = k.val % r + r * (k.val / r) := by rw [quotientEq, residueEq]
          _ = k.val := Nat.mod_add_div _ _
    _ = ((b + r - 1) / r) * residues.card := by
      rw [← Finset.card_range ((b + r - 1) / r)]
      exact Finset.card_product quotients residues
    _ ≤ ((b + r - 1) / r) * d := Nat.mul_le_mul_left _ rootsSmall

/-- If b covers d complete residue cycles, the sparse slots obey the
integer-scaled form of the manuscript's (d+1)b/r bound. -/
theorem coincidentSlots_mul_le (f g : Polynomial (ZMod r)) (different : f ≠ g)
    (degreeF : f.natDegree ≤ d) (degreeG : g.natDegree ≤ d) (enough : d * r ≤ b) :
    (coincidentSlots b f g).card * r ≤ (d + 1) * b := by
  have quotientBound : ((b + r - 1) / r) * r ≤ b + r :=
    (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)
  calc
    (coincidentSlots b f g).card * r ≤ (((b + r - 1) / r) * d) * r :=
      Nat.mul_le_mul_right _ (coincidentSlots_card_le f g different degreeF degreeG)
    _ = d * (((b + r - 1) / r) * r) := by ring
    _ ≤ d * (b + r) := Nat.mul_le_mul_left _ quotientBound
    _ = d * b + d * r := by rw [Nat.mul_add]
    _ ≤ d * b + b := Nat.add_le_add_left enough _
    _ = (d + 1) * b := by rw [Nat.add_mul, Nat.one_mul]

end Counting

section RankCompression

variable {A C : Type*} [Fintype A] [LinearOrder C] {n : ℕ}

private noncomputable def equivToRankImage (key : A → C) (injective : Function.Injective key) :
    A ≃ ↥(Finset.univ.image key) := by
  classical
  refine Equiv.ofBijective
    (fun a => ⟨key a, Finset.mem_image_of_mem key (Finset.mem_univ _)⟩) ⟨?_, ?_⟩
  · intro a a' same
    exact injective (congrArg Subtype.val same)
  · intro rank
    obtain ⟨a, _, h⟩ := Finset.mem_image.1 rank.property
    exact ⟨a, Subtype.ext h⟩

private theorem rankImageCard (key : A → C) (injective : Function.Injective key)
    (size : Fintype.card A = n) : (Finset.univ.image key).card = n := by
  rw [Finset.card_image_of_injective _ injective, Finset.card_univ, size]

/-- Compress an injective key to its ranks without changing any comparison. -/
noncomputable def rankOfKey (key : A → C) (injective : Function.Injective key)
    (size : Fintype.card A = n) : A ≃ Fin n :=
  (equivToRankImage key injective).trans
    ((Finset.univ.image key).orderIsoOfFin (rankImageCard key injective size)).symm.toEquiv

theorem rankOfKey_lt_iff (key : A → C) (injective : Function.Injective key)
    (size : Fintype.card A = n) (a a' : A) :
    rankOfKey key injective size a < rankOfKey key injective size a' ↔ key a < key a' := by
  exact ((Finset.univ.image key).orderIsoOfFin (rankImageCard key injective size)).symm.lt_iff_lt

end RankCompression

section Table

variable [Fact p.Prime] [Fact r.Prime]

/-- The order on the fixed p-letter alphabet at this slot, before deleting
the gaps in the ranks of the retained letters. -/
def restrictedSlotKey (subset : ZMod p ↪ Letter (ZMod r))
    (f : Polynomial (ZMod r)) (rank : ZMod r ≃ Fin r) (j : Fin b) :
    ZMod p → Fin r ×ₗ (ℕ ×ₗ Fin r) :=
  orderKey (f.eval (j.val : ZMod r)) rank rank ∘ subset

omit [Fact p.Prime] in
private theorem restrictedSlotKey_injective (subset : ZMod p ↪ Letter (ZMod r))
    (f : Polynomial (ZMod r)) (rank : ZMod r ≃ Fin r) (j : Fin b) :
    Function.Injective (restrictedSlotKey subset f rank j) :=
  (orderKey_injective _ rank rank).comp subset.injective

/-- The restriction described in §4.3, with each resulting order returned
as a genuine rank permutation of the exact slot-template alphabet. -/
noncomputable def polynomialTemplate (subset : ZMod p ↪ Letter (ZMod r))
    (f : Polynomial (ZMod r)) (rank : ZMod r ≃ Fin r) : SlotTemplate p b :=
  fun j => rankOfKey (restrictedSlotKey subset f rank j)
    (restrictedSlotKey_injective subset f rank j) (ZMod.card p)

/-- Rank compression and restriction cannot increase the unrestricted
order comparison. The same alphabet embedding is used in both slots. -/
theorem polynomialTemplate_slot_length_le (subset : ZMod p ↪ Letter (ZMod r))
    (f g : Polynomial (ZMod r)) (rankF rankG : ZMod r ≃ Fin r) (j : Fin b) :
    commonOrderLength (polynomialTemplate subset f rankF j) (polynomialTemplate subset g rankG j) ≤
      commonOrderLength (orderKey (f.eval (j.val : ZMod r)) rankF rankF)
        (orderKey (g.eval (j.val : ZMod r)) rankG rankG) := by
  have beforeRestrict :=
    commonOrderLength_comp_embedding_le subset
      (orderKey (f.eval (j.val : ZMod r)) rankF rankF)
      (orderKey (g.eval (j.val : ZMod r)) rankG rankG)
  apply le_trans _ beforeRestrict
  apply commonOrderLength_le
  intro s agree
  apply card_le_commonOrderLength
  intro a ha a' ha'
  exact (rankOfKey_lt_iff _ _ _ a a').symm.trans
    ((agree a ha a' ha').trans (rankOfKey_lt_iff _ _ _ a a'))

/-- The two original slot bounds, once the supplied order family has
pairwise LCS at most 4 sqrt(r) in squared form. -/
theorem polynomialTemplate_slot_cost (subset : ZMod p ↪ Letter (ZMod r))
    (f g : Polynomial (ZMod r)) (rankF rankG : ZMod r ≃ Fin r)
    (small : commonOrderLength rankF rankG ^ 2 ≤ 16 * r) (j : Fin b) :
    commonOrderLength (polynomialTemplate subset f rankF j) (polynomialTemplate subset g rankG j) ≤
      if j ∈ coincidentSlots b f g then 16 * r ^ 2 else 4 * r := by
  classical
  have restricted := polynomialTemplate_slot_length_le subset f g rankF rankG j
  by_cases coincides : j ∈ coincidentSlots b f g
  · have eq := mem_coincidentSlots.1 coincides
    rw [eq, commonOrderLength_same_index] at restricted
    have budget : r * commonOrderLength rankF rankG * commonOrderLength rankF rankG ≤ 16 * r ^ 2 := by
      calc
        _ = r * (commonOrderLength rankF rankG ^ 2) := by ring
        _ ≤ r * (16 * r) := Nat.mul_le_mul_left _ small
        _ = _ := by ring
    simpa only [coincides, ite_true] using restricted.trans budget
  · have ne : f.eval (j.val : ZMod r) ≠ g.eval (j.val : ZMod r) :=
      fun h => coincides (mem_coincidentSlots.2 h)
    have bound := (commonOrderLength_distinct_index ne rankF rankF rankG rankG).2.le
    simpa only [coincides, ite_false] using restricted.trans bound

/-- The exact 1540*b*r table bound at the end of §4.3. The only input from
§4.2 is the low-LCS pair of small orders. This proves neither existence
nor the deterministic running time of the family of small orders. -/
theorem polynomialTemplate_score_le (subset : ZMod p ↪ Letter (ZMod r))
    (f g : Polynomial (ZMod r)) (rankF rankG : ZMod r ≃ Fin r)
    (different : f ≠ g) (degreeF : f.natDegree ≤ 95) (degreeG : g.natDegree ≤ 95)
    (enough : 95 * r ≤ b) (small : commonOrderLength rankF rankG ^ 2 ≤ 16 * r) :
    templateScore (polynomialTemplate (b := b) subset f rankF)
        (polynomialTemplate subset g rankG) ≤ 1540 * b * r := by
  classical
  let hits := coincidentSlots b f g
  have sparse : hits.card * r ≤ 96 * b :=
    coincidentSlots_mul_le f g different degreeF degreeG enough
  have filterEq : Finset.univ.filter (fun j => j ∈ hits) = hits := by ext; simp
  calc
    templateScore (polynomialTemplate (b := b) subset f rankF)
          (polynomialTemplate subset g rankG) ≤
        ∑ j : Fin b, (4 * r + if j ∈ hits then 16 * r ^ 2 else 0) := by
      apply Finset.sum_le_sum
      intro j _
      apply (polynomialTemplate_slot_cost subset f g rankF rankG small j).trans
      change (if j ∈ hits then 16 * r ^ 2 else 4 * r) ≤ _
      by_cases good : j ∈ hits
      · simp only [good, ite_true]
        exact Nat.le_add_left _ _
      · simp only [good, ite_false, Nat.add_zero, le_refl]
    _ = b * (4 * r) + hits.card * (16 * r ^ 2) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, filterEq]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul]
    _ = (4 * b + 16 * (hits.card * r)) * r := by ring
    _ ≤ (4 * b + 16 * (96 * b)) * r :=
      Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.mul_le_mul_left 16 sparse) _)
    _ = 1540 * b * r := by ring

end Table

end KiwiLean.R209
