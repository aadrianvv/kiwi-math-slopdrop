import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic

/-! Counting by a final large prime. Each earlier slot has an independent set of
choices; a slot with exponent two encodes two copies of the same factor. -/

namespace KiwiLean.P11a
open Finset Filter
open scoped BigOperators

/-- A slot consists of a finite set of allowed factors and a multiplicity. -/
abbrev FactorSlot := Finset ℕ × ℕ

noncomputable def slotMass (s : FactorSlot) : ℝ :=
  ∑ a ∈ s.1, ((a : ℝ) ^ s.2)⁻¹

/-- The union of the final fibres over all choices of preceding factors. -/
def factorCover (F : ℕ → Finset ℕ) (m : ℕ) : List FactorSlot → Finset ℕ
  | [] => F m
  | s :: ss => s.1.biUnion (fun a => factorCover F (m * a ^ s.2) ss)

theorem mem_factorCover_of_choices (F : ℕ → Finset ℕ) {m n : ℕ}
    (slots : List FactorSlot) (choices : List ℕ)
    (h : List.Forall₂ (fun s a => a ∈ s.1) slots choices)
    (hn : n ∈ F (m * ((slots.zipWith (fun s a => a ^ s.2) choices).prod))) :
    n ∈ factorCover F m slots := by
  induction h generalizing m with
  | nil => simpa [factorCover] using hn
  | @cons s a ss aa ha _ ih =>
    apply mem_biUnion.mpr
    refine ⟨a, ha, ih ?_⟩
    simpa [List.zipWith, mul_assoc] using hn

/-- Products need not have unique representations: the union bound gives the
product of the reciprocal slot masses, including the repeated-factor slots. -/
theorem factorCover_card_le (F : ℕ → Finset ℕ) (B : ℝ)
    (hF : ∀ m : ℕ, 0 < m → ((F m).card : ℝ) ≤ B / m)
    (slots : List FactorSlot)
    (hslots : ∀ s ∈ slots, ∀ a ∈ s.1, 0 < a)
    {m : ℕ} (hm : 0 < m) :
    ((factorCover F m slots).card : ℝ) ≤ B / m * (slots.map slotMass).prod := by
  induction slots generalizing m with
  | nil => simpa [factorCover] using hF m hm
  | cons s ss ih =>
    have htail : ∀ t ∈ ss, ∀ a ∈ t.1, 0 < a :=
      fun t ht => hslots t (List.mem_cons_of_mem _ ht)
    simp only [factorCover, List.map_cons, List.prod_cons]
    calc
      _ ≤ ∑ a ∈ s.1, ((factorCover F (m * a ^ s.2) ss).card : ℝ) := by
        exact_mod_cast card_biUnion_le
      _ ≤ ∑ a ∈ s.1, B / ((m * a ^ s.2 : ℕ) : ℝ) * (ss.map slotMass).prod :=
        sum_le_sum fun a ha =>
          ih htail (Nat.mul_pos hm (Nat.pow_pos (hslots s (by simp) a ha)))
      _ = B / m * (slotMass s * (ss.map slotMass).prod) := by
        unfold slotMass
        rw [sum_mul, mul_sum]
        apply sum_congr rfl
        intro a _
        push_cast
        simp only [div_eq_mul_inv, mul_inv]
        ring

/-- Multiples by a prime larger than the threshold, with product at most x. -/
noncomputable def finalPrimeFibre (x : ℕ) (T : ℝ) (m : ℕ) : Finset ℕ :=
  ((Nat.primesLE (x / m)).filter (fun p : ℕ => T < (p : ℝ))).image (m * ·)

theorem mem_finalPrimeFibre {x m p : ℕ} {T : ℝ} (hm : 0 < m)
    (hp : p.Prime) (hpT : T < (p : ℝ)) (h : m * p ≤ x) :
    m * p ∈ finalPrimeFibre x T m := by
  apply mem_image.mpr
  refine ⟨p, mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨?_, ?_⟩, hpT⟩, rfl⟩
  all_goals first | exact hp | exact (Nat.le_div_iff_mul_le hm).2 (by simpa [mul_comm] using h)

/-- The factor left to the end contributes at most
(20 (log 4 + 1) x / log z) times the reciprocal of the other factors. -/
theorem finalPrimeFibre_card_le :
    ∀ᶠ z : ℝ in atTop, ∀ x m : ℕ, 0 < m →
      ((finalPrimeFibre x (z ^ (1 / 20 : ℝ)) m).card : ℝ) ≤
        (20 * (Real.log 4 + 1) * x / Real.log z) / m := by
  obtain ⟨A, hA⟩ := eventually_atTop.mp
    (Chebyshev.eventually_primeCounting_le (show (0 : ℝ) < 1 by norm_num))
  have hr : Tendsto (fun z : ℝ => z ^ (1 / 20 : ℝ)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  filter_upwards [hr.eventually (eventually_ge_atTop A),
    eventually_gt_atTop (1 : ℝ)] with z hz hzone x m hm
  let X : ℝ := x / (m : ℝ)
  let T : ℝ := z ^ (1 / 20 : ℝ)
  have hL : 0 < Real.log z := Real.log_pos hzone
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hC : 0 ≤ Real.log 4 + 1 := by positivity
  by_cases hTX : T ≤ X
  · have hlog := Real.log_le_log (Real.rpow_pos_of_pos (by linarith) _) hTX
    rw [Real.log_rpow (by linarith : 0 < z)] at hlog
    have hLX : 0 < Real.log X := by linarith
    have hX : 0 ≤ X := div_nonneg (by positivity) hmR.le
    have hCard : ((finalPrimeFibre x T m).card : ℝ) ≤
        ((Nat.primesLE ⌊X⌋₊).card : ℝ) := by
      exact_mod_cast (show (finalPrimeFibre x T m).card ≤ (Nat.primesLE ⌊X⌋₊).card from
        by rw [show ⌊X⌋₊ = x / m from Nat.floor_div_eq_div x m]
           exact (card_image_le).trans (card_filter_le _ _))
    rw [Nat.primesLE_card_eq_primeCounting] at hCard
    refine hCard.trans ((hA X (hz.trans hTX)).trans ?_)
    calc
      (Real.log 4 + 1) * X / Real.log X ≤
          (Real.log 4 + 1) * X / ((1 / 20 : ℝ) * Real.log z) :=
        div_le_div_of_nonneg_left (mul_nonneg hC hX) (by positivity) hlog
      _ = (20 * (Real.log 4 + 1) * x / Real.log z) / m := by
        dsimp [X]
        ring
  · have hEmpty : finalPrimeFibre x T m = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro n hn
      obtain ⟨p, hp, _⟩ := mem_image.mp hn
      obtain ⟨hpm, hpT⟩ := mem_filter.mp hp
      have hcap : p ≤ ⌊X⌋₊ := by
        rw [show ⌊X⌋₊ = x / m from Nat.floor_div_eq_div x m]
        exact ((Nat.mem_primesLE).mp hpm).1
      have hX : 0 ≤ X := div_nonneg (by positivity) hmR.le
      exact hTX ((le_of_lt hpT).trans ((Nat.le_floor_iff hX).mp hcap))
    rw [show finalPrimeFibre x (z ^ (1 / 20 : ℝ)) m = ∅ from hEmpty]
    simp only [card_empty, Nat.cast_zero]
    positivity

/-- Uniform weighted upper bound for any fixed assignment of factor slots. -/
theorem finalPrimeCover_card_le :
    ∀ᶠ z : ℝ in atTop, ∀ (x : ℕ) (slots : List FactorSlot),
      (∀ s ∈ slots, ∀ a ∈ s.1, 0 < a) →
      ((factorCover (finalPrimeFibre x (z ^ (1 / 20 : ℝ))) 1 slots).card : ℝ) ≤
        (20 * (Real.log 4 + 1) * x / Real.log z) * (slots.map slotMass).prod := by
  filter_upwards [finalPrimeFibre_card_le] with z hz x slots hs
  simpa using factorCover_card_le _ _ (hz x) slots hs (m := 1) (by decide)

#print axioms mem_factorCover_of_choices
#print axioms factorCover_card_le
#print axioms mem_finalPrimeFibre
#print axioms finalPrimeFibre_card_le
#print axioms finalPrimeCover_card_le

end KiwiLean.P11a
