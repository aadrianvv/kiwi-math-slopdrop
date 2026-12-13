module

public import KiwiLean.P5a.PolicyCode
public import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Data.List.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counting candidate words in the fine bins

Every increasing word is determined by its multiplicities. Their mean is 128,
so the prefix code uses at most 28 bits per bin on average. Padding to this
common length gives a finite set of candidates and a uniform union bound.
-/

@[expose] public section

namespace KiwiLean.P5a.FineBins

open PolicyCode MeasureTheory Real Finset

variable {D : ℕ} {w : List ℕ}

def candidates (D : ℕ) : Set (List ℕ) :=
  {w | w.length = 128 * D ∧ w.Pairwise (· ≤ ·) ∧ ∀ i ∈ w, i < D}

private def multiplicities (D : ℕ) (w : List ℕ) : List ℕ :=
  (List.range D).map (fun i => w.count i)

private theorem multiplicities_sum (hw : w ∈ candidates D) :
    (multiplicities D w).sum = 128 * D := by
  unfold multiplicities
  rw [← List.sum_toFinset _ List.nodup_range, ← hw.1, ← List.sum_toFinset_count_eq_length w]
  symm
  apply sum_subset
  · intro i hi
    exact List.mem_toFinset.mpr (List.mem_range.mpr (hw.2.2 i (List.mem_toFinset.mp hi)))
  · intro i _ hi
    exact List.count_eq_zero_of_not_mem (fun h => hi (List.mem_toFinset.mpr h))

private theorem multiplicities_inj (D : ℕ) :
    Set.InjOn (multiplicities D) (candidates D) := by
  intro w hw v hv h
  refine List.Perm.eq_of_pairwise (fun _ _ _ _ => le_antisymm) hw.2.1 hv.2.1 ?_
  refine List.perm_iff_count.mpr (fun i => ?_)
  by_cases hi : i < D
  · exact List.map_inj_left.mp h i (List.mem_range.mpr hi)
  · rw [List.count_eq_zero_of_not_mem (fun h => hi (hw.2.2 i h)),
        List.count_eq_zero_of_not_mem (fun h => hi (hv.2.2 i h))]

private theorem encode_prefix {l r : List ℕ} {u v : List Bool}
    (hl : l.length = r.length) (h : encode l ++ u = encode r ++ v) : l = r := by
  induction l generalizing r with
  | nil => simpa using hl.symm
  | cons m l ih =>
    cases r with
    | nil => simp at hl
    | cons n r =>
      rw [encode_cons, encode_cons, List.append_assoc, List.append_assoc] at h
      obtain ⟨hmn, htail⟩ := word_prefix m n h
      exact congrArg₂ List.cons hmn (ih (by simpa using hl) htail)

private theorem code_length (hw : w ∈ candidates D) :
    (encode (multiplicities D w)).length ≤ 28 * D := by
  have hlog : log (1 + 128) ≤ 6 := by
    refine (log_le_log (by norm_num) (show (1:ℝ) + 128 ≤ (3/2)^12 by norm_num)).trans ?_
    rw [log_pow]
    norm_num
    linarith only [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3/2)]
  have h := encode_length_of_sum_le (multiplicities D w) (A := 128) (by norm_num) (by
    rw [multiplicities_sum hw]
    simp [multiplicities, mul_comm])
  rw [show (multiplicities D w).length = D by simp [multiplicities]] at h
  have hr : ((encode (multiplicities D w)).length : ℝ) ≤ 28 * D := by
    refine h.trans ((mul_le_mul_of_nonneg_left (add_le_add_right hlog 1)
      (show (0:ℝ) ≤ 4 * D by positivity)).trans ?_)
    exact le_of_eq (by ring)
  exact_mod_cast hr

private def padded (D : ℕ) (w : List ℕ) : List Bool :=
  let c := encode (multiplicities D w)
  c ++ List.replicate (28 * D - c.length) false

private theorem padded_inj (D : ℕ) : Set.InjOn (padded D) (candidates D) := by
  intro w hw v hv h
  exact multiplicities_inj D hw hv (encode_prefix (by simp [multiplicities]) h)

private def strings (n : ℕ) : Finset (List Bool) :=
  (univ : Finset (Fin n → Bool)).image List.ofFn

private theorem padded_mem (D : ℕ) :
    Set.MapsTo (padded D) (candidates D) (strings (28 * D)) := by
  intro w hw
  have hl : (padded D w).length = 28 * D := by
    simp only [padded, List.length_append, List.length_replicate]
    exact Nat.add_sub_of_le (code_length hw)
  rw [← hl]
  exact mem_image.mpr ⟨_, mem_univ _, List.ofFn_get _⟩

theorem finite_words (D : ℕ) : (candidates D).Finite :=
  Set.Finite.of_injOn (padded_mem D) (padded_inj D) (Finset.finite_toSet _)

/-- All nondecreasing words of length 128D over the D bins. -/
noncomputable def words (D : ℕ) : Finset (List ℕ) := (finite_words D).toFinset

theorem mem_words : w ∈ words D ↔
    w.length = 128 * D ∧ w.Pairwise (· ≤ ·) ∧ ∀ i ∈ w, i < D :=
  Set.Finite.mem_toFinset _

theorem card_words_le_pow (D : ℕ) : (words D).card ≤ 2 ^ (28 * D) := by
  have h : (↑(words D) : Set (List ℕ)) = candidates D := Set.Finite.coe_toFinset _
  refine (card_le_card_of_injOn (padded D) (t := strings (28 * D))
    (h.symm ▸ padded_mem D) (h.symm ▸ padded_inj D)).trans ?_
  unfold strings
  exact card_image_le.trans (by simp)

theorem card_words (D : ℕ) : ((words D).card : ℝ) ≤ exp (128 * (D:ℝ) / 4) := by
  calc
    _ ≤ (2:ℝ) ^ (28 * D) := by exact_mod_cast card_words_le_pow D
    _ ≤ exp 1 ^ (28 * D) := by
      exact pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp (1:ℝ)]) _
    _ ≤ _ := by
      rw [← exp_nat_mul, exp_le_exp]
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) D]

theorem words_union {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (D : ℕ) (E : List ℕ → Set Ω)
    (hE : ∀ w ∈ words D, μ.real (E w) ≤ exp (-(128 * (D:ℝ)) / 2)) :
    μ.real (⋃ w ∈ words D, E w) ≤ exp (-(128 * (D:ℝ)) / 4) := by
  refine (measureReal_biUnion_finset_le (words D) E).trans ((sum_le_sum hE).trans ?_)
  rw [sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (card_words D) (exp_pos _).le).trans ?_
  rw [← exp_add]
  exact le_of_eq (by congr 1; ring)

end KiwiLean.P5a.FineBins
