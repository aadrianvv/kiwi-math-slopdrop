module

public import KiwiLean.Audit2_3Budget
public import KiwiLean.Audit2_3Charges
public import KiwiLean.Audit2_3ColorCount
public import KiwiLean.Audit2_3ColorPairs
public import KiwiLean.Audit2_3Pair
public import KiwiLean.Audit2_3Variable

import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset

/-!
# The exact sextic-cover minimum

The local incidence and colour-count identities instantiate the integer
rounding argument. The colour-one class attains the resulting lower bound
among all covers and among all colour classes.
-/

@[expose] public section

namespace KiwiLean.Audit2_3

open Finset

variable (n : ℕ) [NeZero n]

/-- The four exact colour-one identities used by the integer rounding argument. -/
theorem colorClass_charge_counts :
    typeCount (colorClass n) [6] =
      (if 2 ∣ n then 0 else 1) * (if 3 ∣ n then 0 else 1) ∧
    typeCount (colorClass n) [4, 2] + typeCount (colorClass n) [6] =
      (if 2 ∣ n then 0 else n) ∧
    2 * typeCount (colorClass n) [3, 3] + typeCount (colorClass n) [6] =
      (if 3 ∣ n then 0 else n) ∧
    3 * typeCount (colorClass n) [2, 2, 2] + typeCount (colorClass n) [4, 2] =
      (if 2 ∣ n then 0 else n.choose 2) := by
  have h6 : typeCount (colorClass n) [6] =
      (if 2 ∣ n then 0 else 1) * (if 3 ∣ n then 0 else 1) := by
    change typeCount (colorClass n) ({6} : Multiset ℕ) = _
    simpa only [residueUnitFlag_six, residueUnitFlag_two, residueUnitFlag_three] using
      typeCount_color_six n
  have h42 : typeCount (colorClass n) [4, 2] =
      (if 2 ∣ n then 0 else 1) * (n - (if 3 ∣ n then 0 else 1)) := by
    change typeCount (colorClass n) ({4, 2} : Multiset ℕ) = _
    simpa only [residueUnitFlag_two, residueUnitFlag_three] using typeCount_color_42 n
  have h33 : 2 * typeCount (colorClass n) [3, 3] =
      (if 3 ∣ n then 0 else 1) * (n - (if 2 ∣ n then 0 else 1)) := by
    change 2 * typeCount (colorClass n) ({3, 3} : Multiset ℕ) = _
    simpa only [residueUnitFlag_two, residueUnitFlag_three] using double_typeCount_color_33 n
  refine ⟨h6, ?_, ?_, ?_⟩
  · have hn := Nat.pos_of_ne_zero (NeZero.ne n)
    by_cases h2 : 2 ∣ n <;> by_cases h3 : 3 ∣ n <;>
      simp [h2, h3] at h6 h42 ⊢ <;> omega
  · have hn := Nat.pos_of_ne_zero (NeZero.ne n)
    by_cases h2 : 2 ∣ n <;> by_cases h3 : 3 ∣ n <;>
      simp [h2, h3] at h6 h33 ⊢ <;> omega
  · change 3 * typeCount (colorClass n) ({2, 2, 2} : Multiset ℕ) +
      typeCount (colorClass n) ({4, 2} : Multiset ℕ) = _
    rw [typeCount_color_222_card, typeCount_color_42_card]
    exact triple_pair_color_count n

/-- Exact colour-one slack in the normalization by 144. -/
theorem colorClass_sexticCharges_eq :
    sexticCharges (colorClass n) =
      (if 2 ∣ n then 0 else 1) * (6 * n.choose 2 + 21 * n) +
        8 * (if 3 ∣ n then 0 else 1) * n +
        24 * (if 2 ∣ n then 0 else 1) * (if 3 ∣ n then 0 else 1) := by
  obtain ⟨h6, h42, h33, h222⟩ := colorClass_charge_counts n
  unfold sexticCharges
  by_cases h2 : 2 ∣ n <;> by_cases h3 : 3 ∣ n <;>
    simp [h2, h3] at h6 h42 h33 h222 ⊢ <;> omega

/-- Every cover has at least as many sextics as the colour-one class. -/
theorem colorClass_card_le_cover (C : Finset (Sym (ZMod n) 6)) (hC : IsCover C) :
    (colorClass n).card ≤ C.card := by
  have ha : totalQuinticWeight (ZMod n) + 18 * typeCount C [2, 2, 2] +
      16 * typeCount C [3, 3] + 27 * typeCount C [4, 2] + 53 * typeCount C [6] +
      91 * typeSurplus C [5] + 53 * typeSurplus C [4, 1] + 64 * typeSurplus C [3, 2] +
      42 * typeSurplus C [2, 2, 1] + 38 * typeSurplus C [3, 1, 1] ≤ 144 * C.card := by
    have h := fractional_budget_lower C hC
    unfold sexticCharges usedSurplusCharges at h
    omega
  have hb : 144 * (colorClass n).card = totalQuinticWeight (ZMod n) +
      18 * typeCount (colorClass n) [2, 2, 2] + 16 * typeCount (colorClass n) [3, 3] +
      27 * typeCount (colorClass n) [4, 2] + 53 * typeCount (colorClass n) [6] := by
    simpa only [sexticCharges, Nat.add_assoc] using
      fractional_budget_exact (colorClass n) (colorClass_multiplicity n)
  have hv (h : ¬ 2 ∣ n) :
      n ≤ typeCount C [4, 2] + typeCount C [6] + typeSurplus C [4, 1] + typeSurplus C [5] := by
    simpa only [ZMod.card] using variable_parity C hC (by simpa only [ZMod.card] using h)
  have hp (h : ¬ 2 ∣ n) :
      n.choose 2 ≤ typeCount C [4, 2] + 3 * typeCount C [2, 2, 2] +
        typeSurplus C [3, 2] + typeSurplus C [2, 2, 1] := by
    have hn : Odd n := Nat.odd_iff.mpr (by
      have hmod2 : n % 2 ≠ 0 := fun he => h (Nat.dvd_of_mod_eq_zero he)
      omega)
    change n.choose 2 ≤ typeCount C ({4, 2} : Multiset ℕ) +
      3 * typeCount C ({2, 2, 2} : Multiset ℕ) + typeSurplus C ({3, 2} : Multiset ℕ) +
      typeSurplus C ({2, 2, 1} : Multiset ℕ)
    simpa only [ZMod.card] using pair_parity_charge C hC (by simpa only [ZMod.card] using hn)
  have h3 (h : ¬ 3 ∣ n) :
      n ≤ typeCount C [6] + 2 * typeCount C [3, 3] + typeSurplus C [3, 1, 1] +
        typeSurplus C [4, 1] + typeSurplus C [5] + typeSurplus C [3, 2] := by
    simpa only [ZMod.card] using variable_mod_three C hC (by simpa only [ZMod.card] using h)
  obtain ⟨hb6, hb42, hb33, hb222⟩ := colorClass_charge_counts n
  exact charge_rounding ha hb hv hp h3 hb6 hb42 hb33 hb222

/-- The sextics of a specified residue in the sum colouring. -/
def colorClassAt (a : ZMod n) : Finset (Sym (ZMod n) 6) :=
  univ.filter fun m => color m = a

@[simp] theorem colorClassAt_one : colorClassAt n 1 = colorClass n := rfl

/-- Every residue class covers the quintics. -/
theorem isCover_colorClassAt (a : ZMod n) : IsCover (colorClassAt n a) := by
  intro q
  change 0 < ((colorClassAt n a).filter (Divides q)).card
  apply Finset.card_pos.mpr
  refine ⟨Sym.cons (a - color q) q, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
  · apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    change ((a - color q) ::ₘ q.val).sum = a
    rw [Multiset.sum_cons]
    exact sub_add_cancel _ _
  · exact Multiset.le_cons_self _ _

/-- The number of sextics in the colour-one class is the least attainable cover size. -/
theorem colorClass_card_isLeast_cover :
    IsLeast {k : ℕ | ∃ C : Finset (Sym (ZMod n) 6), IsCover C ∧ C.card = k}
      (colorClass n).card := by
  refine ⟨⟨colorClass n, colorClass_isCover n, rfl⟩, ?_⟩
  rintro _ ⟨C, hC, rfl⟩
  exact colorClass_card_le_cover n C hC

/-- The colour-one class also has the least cardinality among all residue classes. -/
theorem colorClass_card_isLeast_color :
    IsLeast {k : ℕ | ∃ a : ZMod n, (colorClassAt n a).card = k} (colorClass n).card := by
  refine ⟨⟨1, by rw [colorClassAt_one]⟩, ?_⟩
  rintro _ ⟨a, rfl⟩
  exact colorClass_card_le_cover n _ (isCover_colorClassAt n a)

private noncomputable def coverCardinalities : Finset ℕ := by
  classical
  exact ((univ : Finset (Finset (Sym (ZMod n) 6))).filter IsCover).image Finset.card

private theorem mem_coverCardinalities {k : ℕ} :
    k ∈ coverCardinalities n ↔ ∃ C : Finset (Sym (ZMod n) 6), IsCover C ∧ C.card = k := by
  classical
  simp only [coverCardinalities, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem coverCardinalities_nonempty : (coverCardinalities n).Nonempty :=
  ⟨_, (mem_coverCardinalities n).mpr ⟨colorClass n, colorClass_isCover n, rfl⟩⟩

/-- The minimum of the finite set of attainable sextic cover sizes. -/
@[no_expose] noncomputable def minimumCover : ℕ :=
  (coverCardinalities n).min' (coverCardinalities_nonempty n)

/-- The minimum size of a residue class in the sextic sum colouring. -/
noncomputable def minimumColorClass : ℕ :=
  ((univ : Finset (ZMod n)).image (fun a => (colorClassAt n a).card)).min'
    ((show (univ : Finset (ZMod n)).Nonempty from ⟨1, Finset.mem_univ _⟩).image _)

theorem minimumCover_eq_colorClass_card : minimumCover n = (colorClass n).card := by
  unfold minimumCover
  refine le_antisymm (Finset.min'_le _ _ ((mem_coverCardinalities n).mpr
    (colorClass_card_isLeast_cover n).1)) ?_
  exact (colorClass_card_isLeast_cover n).2 ((mem_coverCardinalities n).mp
    (Finset.min'_mem _ _))

theorem minimumColorClass_eq_colorClass_card : minimumColorClass n = (colorClass n).card := by
  unfold minimumColorClass
  refine le_antisymm (Finset.min'_le _ _ (Finset.mem_image.mpr ⟨1, Finset.mem_univ _, ?_⟩)) ?_
  · rw [colorClassAt_one]
  · apply Finset.le_min'
    intro k hk
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hk
    exact (colorClass_card_isLeast_color n).2 ⟨a, ha⟩

theorem minimumCover_eq_minimumColorClass : minimumCover n = minimumColorClass n :=
  (minimumCover_eq_colorClass_card n).trans (minimumColorClass_eq_colorClass_card n).symm

#print axioms colorClass_card_le_cover
#print axioms minimumCover_eq_colorClass_card
#print axioms minimumCover_eq_minimumColorClass

end KiwiLean.Audit2_3
