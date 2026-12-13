module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! A union bound over witnesses for a sample without replacement. -/

@[expose] public section
namespace KiwiLean.P16a
open Finset

namespace Random
variable {a b k m : ℕ}

lemma choose_cross (hab : b ≤ a) (k : ℕ) :
    b.choose k * a^k ≤ a.choose k * b^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : (b-k) * a ≤ (a-k) * b := by
      by_cases hk : k ≤ b
      · rw [Nat.sub_mul, Nat.sub_mul, Nat.mul_comm b a]
        exact Nat.sub_le_sub_left (Nat.mul_le_mul_left k hab) _
      · simp [Nat.sub_eq_zero_of_le (by omega : b ≤ k)]
    apply (Nat.mul_le_mul_left_iff (show 0 < k+1 by omega)).mp
    calc
      _ = b.choose k * a^k * ((b-k)*a) := by
        rw [← mul_assoc, mul_comm (k+1), Nat.choose_succ_right_eq, pow_succ]
        ring
      _ ≤ a.choose k * b^k * ((a-k)*b) := Nat.mul_le_mul ih h
      _ = _ := by
        rw [← mul_assoc (k+1), mul_comm (k+1), Nat.choose_succ_right_eq, pow_succ]
        ring

/-- The probability of drawing k elements of a distinguished subset
without replacement is at most the corresponding probability with replacement. -/
lemma choose_ratio (hab : b ≤ a) (ha : 0 < a) (k : ℕ) :
    (b.choose k : ℝ) ≤ a.choose k * ((b : ℝ) / a)^k := by
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  exact_mod_cast choose_cross hab k

variable {α : Type} [DecidableEq α] {X Y : Finset α}

/-- A fixed k-element witness determines all but m-k members of a sample. -/
private lemma contains_bound (hY : Y ⊆ X) (hk : Y.card = k) :
    #{T ∈ X.powersetCard m | Y ⊆ T} ≤ (X.card-k).choose (m-k) := by
  rw [← hk, ← card_sdiff_of_subset hY, ← card_powersetCard]
  refine card_le_card_of_injOn (fun T => T \ Y) ?_ ?_
  · intro T hT
    obtain ⟨hT, hYT⟩ := mem_filter.mp hT
    obtain ⟨htx, hmt⟩ := mem_powersetCard.mp hT
    exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff htx Subset.rfl,
      by rw [card_sdiff_of_subset hYT, hmt]⟩
  · intro T hT U hU he
    have ht := (mem_filter.mp hT).2
    have hu := (mem_filter.mp hU).2
    exact (sdiff_union_of_subset ht).symm.trans
      ((congrArg (· ∪ Y) he).trans (sdiff_union_of_subset hu))

private lemma sample_count (hY : Y ⊆ X) (m k : ℕ) :
    #{T ∈ X.powersetCard m | k ≤ (T ∩ Y).card} ≤
      Y.card.choose k * (X.card-k).choose (m-k) := by
  let U (W : Finset α) := (X.powersetCard m).filter fun T => W ⊆ T
  have hs : {T ∈ X.powersetCard m | k ≤ (T ∩ Y).card} ⊆ (Y.powersetCard k).biUnion U := by
    intro T hT
    obtain ⟨ht, hk⟩ := mem_filter.mp hT
    obtain ⟨W, hw, hkw⟩ := exists_subset_card_eq hk
    exact mem_biUnion.mpr ⟨W, mem_powersetCard.mpr ⟨hw.trans inter_subset_right, hkw⟩,
      mem_filter.mpr ⟨ht, hw.trans inter_subset_left⟩⟩
  refine (card_le_card hs).trans (card_biUnion_le.trans ?_)
  rw [← card_powersetCard, ← smul_eq_mul, ← sum_const]
  refine sum_le_sum fun W hW => ?_
  obtain ⟨hw, hkw⟩ := mem_powersetCard.mp hW
  exact contains_bound (hw.trans hY) hkw

lemma sample_bound (hY : Y ⊆ X) (hx : 0 < X.card) (m k : ℕ)
    {p : ℝ} (hp : (Y.card : ℝ) ≤ X.card * p) :
    (#{T ∈ X.powersetCard m | k ≤ (T ∩ Y).card} : ℝ) ≤
      (X.card.choose m : ℝ) * m.choose k * p^k := by
  by_cases hk : k ≤ m
  · have hxy := choose_ratio (card_le_card hY) hx k
    have hp' : (Y.card : ℝ) / X.card ≤ p := (div_le_iff₀' (by positivity)).mpr hp
    have hr := hxy.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hp' k) (by positivity))
    calc
      _ ≤ (Y.card.choose k : ℝ) * (X.card-k).choose (m-k) := by
        exact_mod_cast sample_count hY m k
      _ ≤ _ := by
        have hcast : (X.card.choose m : ℝ) * m.choose k =
            X.card.choose k * (↑((X.card-k).choose (m-k)) : ℝ) := by
          exact_mod_cast Nat.choose_mul (n := X.card) hk
        rw [hcast, mul_right_comm]
        exact mul_le_mul_of_nonneg_right hr (by positivity)
  · have he : {T ∈ X.powersetCard m | k ≤ (T ∩ Y).card} = ∅ := by
      apply eq_empty_of_forall_notMem
      intro T hT
      obtain ⟨ht, htk⟩ := mem_filter.mp hT
      exact hk (htk.trans ((card_le_card inter_subset_left).trans_eq
        (mem_powersetCard.mp ht).2))
    simp [he, Nat.choose_eq_zero_of_lt (lt_of_not_ge hk)]

private lemma union_bound {β : Type} (I : Finset β) (E : β → Finset α)
    (f : β → ℝ) (hf : ∀ i ∈ I, ((E i).card : ℝ) ≤ f i) :
    ((I.biUnion E).card : ℝ) ≤ ∑ i ∈ I, f i := by
  refine le_trans ?_ (sum_le_sum hf)
  exact_mod_cast (card_biUnion_le (s := I) (t := E))

/-- The probability space is the collection of all m-element subfamilies
of the r-element subsets of P. The estimate counts every failing family
at least once, by a set S of vertices and |S|+1 edges supported there. -/
theorem sparse_family {P : Finset ℕ} {m r L : ℕ} (hP : 0 < P.card) (hrP : r ≤ P.card)
    (hm : m ≤ P.card.choose r)
    (hsum : (∑ s ∈ range (L+1), (P.card.choose s : ℝ) * m.choose (s+1) *
      ((s : ℝ) / P.card)^(r*(s+1))) < 1) :
    ∃ T ∈ (P.powersetCard r).powersetCard m,
      ∀ S ⊆ P, S.card ≤ L → (T ∩ S.powersetCard r).card ≤ S.card := by
  let X := P.powersetCard r
  let Ω := X.powersetCard m
  let E (s : ℕ) (S : Finset ℕ) := Ω.filter fun T => s+1 ≤ (T ∩ S.powersetCard r).card
  let U (s : ℕ) := (P.powersetCard s).biUnion (E s)
  have hx : X.card = P.card.choose r := card_powersetCard _ _
  have hx₀ : 0 < X.card := hx.symm ▸ Nat.choose_pos hrP
  have hw : Ω.card = X.card.choose m := card_powersetCard _ _
  have hw₀ : 0 < (Ω.card : ℝ) := Nat.cast_pos.mpr (by rw [hw,hx]; exact Nat.choose_pos hm)
  have hu (s : ℕ) : ((U s).card : ℝ) ≤ (P.card.choose s : ℝ) *
      ((Ω.card : ℝ) * m.choose (s+1) * ((s : ℝ) / P.card)^(r*(s+1))) := by
    rw [← card_powersetCard, ← nsmul_eq_mul, ← sum_const]
    apply union_bound
    intro S hS
    obtain ⟨hSP, hsc⟩ := mem_powersetCard.mp hS
    have hY : S.powersetCard r ⊆ X := by
      intro A hA
      obtain ⟨ha,hc⟩ := mem_powersetCard.mp hA
      exact mem_powersetCard.mpr ⟨ha.trans hSP,hc⟩
    rw [hw, pow_mul]
    apply sample_bound hY hx₀
    rw [card_powersetCard, hsc, hx]
    exact choose_ratio (hsc ▸ card_le_card hSP) hP r
  have hbad : ((range (L+1)).biUnion U).card < Ω.card := by
    apply (Nat.cast_lt (α := ℝ)).mp
    have he := mul_lt_mul_of_pos_left hsum hw₀
    rw [mul_one, mul_sum] at he
    refine lt_of_le_of_lt (union_bound _ _ _ ?_) he
    intro s _
    exact (hu s).trans_eq (by ring)
  obtain ⟨T, ht, hgood⟩ := exists_mem_notMem_of_card_lt_card hbad
  refine ⟨T, ht, fun S hS hl => ?_⟩
  by_contra! h
  exact hgood (mem_biUnion.mpr ⟨S.card, mem_range.mpr (by omega),
    mem_biUnion.mpr ⟨S, mem_powersetCard.mpr ⟨hS, rfl⟩, mem_filter.mpr ⟨ht, h⟩⟩⟩)

end Random

/-- Sampling without replacement gives distinct labelled edges. -/
theorem exists_sparse_of_sum {P : Finset ℕ} {m r L : ℕ} (hP : 0 < P.card) (hrP : r ≤ P.card)
    (hm : m ≤ P.card.choose r)
    (hsum : (∑ s ∈ range (L+1), (P.card.choose s : ℝ) * m.choose (s+1) *
      ((s : ℝ) / P.card)^(r*(s+1))) < 1) :
    ∃ A : Fin m → Finset ℕ, Function.Injective A ∧ (∀ i, A i ⊆ P) ∧ (∀ i, (A i).card = r) ∧
      ∀ S ⊆ P, S.card ≤ L → (univ.filter fun i => A i ⊆ S).card ≤ S.card := by
  obtain ⟨T, ht, hgood⟩ := Random.sparse_family hP hrP hm hsum
  obtain ⟨hT, hcard⟩ := mem_powersetCard.mp ht
  let e := (equivFinOfCardEq hcard).symm
  let A (i : Fin m) := (e i).val
  have hi : Function.Injective A := fun _ _ he => e.injective (Subtype.ext he)
  have he (i : Fin m) : A i ⊆ P ∧ (A i).card = r :=
    mem_powersetCard.mp (hT (e i).property)
  refine ⟨A, hi, fun i => (he i).1, fun i => (he i).2, fun S hS hl => ?_⟩
  refine le_trans (card_le_card_of_injOn A ?_ hi.injOn) (hgood S hS hl)
  intro i h
  exact mem_inter.mpr ⟨(e i).property, mem_powersetCard.mpr ⟨(mem_filter.mp h).2,(he i).2⟩⟩

end KiwiLean.P16a
