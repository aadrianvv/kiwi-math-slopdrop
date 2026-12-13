module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Reduction of the scalar inequality for the maximum of two iid samples
to its two-point case. We perturb the law on three atoms at a time,
preserving its mass and mean entropy until one of the weights vanishes. -/

@[expose] public section
namespace KiwiLean.P6a
open Finset
open scoped Classical
noncomputable section

namespace Mixture
variable {ι : Type*} {s : Finset ι} {x p d : ι → ℝ} {h : ℝ → ℝ}

private def pair (s : Finset ι) (x p d : ι → ℝ) : ℝ :=
  ∑ i ∈ s, p i * ∑ j ∈ s, d j * max (x i) (x j)

private lemma pair_eq (s : Finset ι) (x p d : ι → ℝ) :
    pair s x p d = ∑ i ∈ s, ∑ j ∈ s, p i * d j * max (x i) (x j) := by
  simp only [pair, mul_sum, mul_assoc]

private lemma pair_mem (hx : ∀ i ∈ s, x i ∈ Set.Ioc (0 : ℝ) 1)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hs : ∑ i ∈ s, p i = 1) :
    pair s x p p ∈ Set.Ioc (0 : ℝ) 1 := by
  obtain ⟨i, hi, hpi⟩ : ∃ i ∈ s, 0 < p i := by
    by_contra! h
    have hz := sum_eq_zero fun j hj => le_antisymm (h j hj) (hp j hj)
    linarith
  rw [pair_eq]
  constructor
  · have hn (j) (hj : j ∈ s) (k) (hk : k ∈ s) :
        0 ≤ p j * p k * max (x j) (x k) :=
      mul_nonneg (mul_nonneg (hp j hj) (hp k hk)) ((hx j hj).1.le.trans (le_max_left ..))
    refine sum_pos' (fun j hj => sum_nonneg (hn j hj)) ⟨i, hi,
      sum_pos' (hn i hi) ⟨i, hi, ?_⟩⟩
    rw [max_self]
    exact mul_pos (mul_pos hpi hpi) (hx i hi).1
  · calc
      _ ≤ ∑ i ∈ s, ∑ j ∈ s, p i * p j := by
        exact sum_le_sum fun i hi => sum_le_sum fun j hj =>
          mul_le_of_le_one_right (mul_nonneg (hp i hi) (hp j hj))
            (max_le (hx i hi).2 (hx j hj).2)
      _ = 1 := by rw [← sum_mul_sum, hs, one_mul]

private lemma pair_step (s : Finset ι) (x p d : ι → ℝ) (t : ℝ) :
    pair s x (fun i => p i + t * d i) (fun i => p i + t * d i) =
    pair s x p p + t * (pair s x d p + pair s x p d) + t^2 * pair s x d d := by
  simp only [pair_eq, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- Select the sign of a direction so the linear term also decreases. -/
private lemma orient (s : Finset ι) (x p d : ι → ℝ) (h : ℝ → ℝ)
    (ht : ∑ i ∈ s, d i = 0) (hh : ∑ i ∈ s, d i * h (x i) = 0)
    (hq : pair s x d d ≤ 0) (hn : ∃ i ∈ s, d i < 0) :
    ∃ e : ι → ℝ, (∑ i ∈ s, e i) = 0 ∧ (∑ i ∈ s, e i * h (x i)) = 0 ∧
      (∃ i ∈ s, e i < 0) ∧ ∀ t : ℝ, 0 ≤ t →
        pair s x (fun i => p i + t * e i) (fun i => p i + t * e i) ≤ pair s x p p := by
  rcases le_total (pair s x d p + pair s x p d) 0 with hl | hl
  · refine ⟨d, ht, hh, hn, fun t ht' => ?_⟩
    rw [pair_step]
    linarith only [mul_nonpos_of_nonneg_of_nonpos ht' hl,
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) hq]
  · have hn' : ∃ i ∈ s, -d i < 0 := by
      by_contra! hn'
      obtain ⟨i, hi, hdi⟩ := hn
      have := sum_pos' hn' ⟨i, hi, neg_pos.mpr hdi⟩
      rw [sum_neg_distrib, ht, neg_zero] at this
      exact lt_irrefl _ this
    refine ⟨fun i => -d i, by simp [sum_neg_distrib, ht],
      by simp [neg_mul, sum_neg_distrib, hh], hn', fun t ht' => ?_⟩
    simp only [mul_neg, ← neg_mul]
    rw [pair_step]
    linarith only [mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht') hl,
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (-t)) hq]

/-- Follow the selected direction up to the first zero weight. -/
private lemma step (hp : ∀ i ∈ s, 0 < p i) (hd : ∃ i ∈ s, d i < 0) :
    ∃ t : ℝ, 0 ≤ t ∧ (∀ i ∈ s, 0 ≤ p i + t * d i) ∧ ∃ i ∈ s, p i + t * d i = 0 := by
  obtain ⟨i, hi, hdi⟩ := hd
  obtain ⟨j, hj, hjmin⟩ := (s.filter fun k => d k < 0).exists_min_image
    (fun k => p k / (-d k)) ⟨i, mem_filter.mpr ⟨hi, hdi⟩⟩
  obtain ⟨hj, hdj⟩ := mem_filter.mp hj
  have ht := (div_pos (hp j hj) (neg_pos.mpr hdj)).le
  refine ⟨_, ht, fun k hk => ?_, j, hj, ?_⟩
  · rcases lt_or_ge (d k) 0 with hdk | hdk
    · have h := (le_div_iff₀ (neg_pos.mpr hdk)).mp (hjmin k (mem_filter.mpr ⟨hk, hdk⟩))
      linarith only [h]
    · exact add_nonneg (hp k hk).le (mul_nonneg ht hdk)
  · linarith only [div_mul_cancel₀ (p j) (neg_pos.mpr hdj).ne']

/-- The second-order term along a transfer from a middle point to two
outer points is minus a sum of squares times nonnegative gaps. -/
private lemma direction (h : ℝ → ℝ) (x : ι → ℝ) (hs : 2 < s.card) :
    ∃ d : ι → ℝ, (∑ i ∈ s, d i) = 0 ∧ (∑ i ∈ s, d i * h (x i)) = 0 ∧
      pair s x d d ≤ 0 ∧ ∃ i ∈ s, d i < 0 := by
  obtain ⟨i, hi, hmin⟩ := s.exists_min_image x (card_pos.mp (by omega))
  have hs' : 1 < (s.erase i).card := by rw [card_erase_of_mem hi]; omega
  obtain ⟨j, hj, hjmin⟩ := (s.erase i).exists_min_image x (card_pos.mp (by omega))
  obtain ⟨k, hk, hkj⟩ := exists_mem_ne hs' j
  have hjk := hjmin k hk
  obtain ⟨hji, hj⟩ := mem_erase.mp hj
  obtain ⟨hki, hk⟩ := mem_erase.mp hk
  have hij := hmin j hj
  have hik := hmin k hk
  by_cases he : h (x i) = h (x k)
  · let d (l : ι) := (if l = i then (1:ℝ) else 0) - (if l = k then 1 else 0)
    have calcD (f : ι → ℝ) : ∑ l ∈ s, d l * f l = f i - f k := by
      simp [d, sub_mul, ite_mul, sum_sub_distrib, hi, hk]
    refine ⟨d, by simpa using calcD (fun _ => 1), by rw [calcD, he, sub_self], ?_,
      k, hk, by simp [d, hki]⟩
    unfold pair
    rw [calcD, calcD, calcD, max_self, max_self, max_eq_right hik, max_eq_left hik]
    linarith
  · let a := (h (x j) - h (x k)) / (h (x i) - h (x k))
    have ha : a * (h (x i) - h (x k)) = h (x j) - h (x k) :=
      div_mul_cancel₀ _ (sub_ne_zero.mpr he)
    let d (l : ι) := (if l = i then a else 0) - (if l = j then 1 else 0) +
      (if l = k then 1 - a else 0)
    have calcD (f : ι → ℝ) :
        ∑ l ∈ s, d l * f l = a * f i - f j + (1 - a) * f k := by
      simp [d, add_mul, sub_mul, ite_mul, sum_sub_distrib, sum_add_distrib, hi, hj, hk]
    refine ⟨d, ?_, ?_, ?_, j, hj, by simp [d, hji, hkj.symm]⟩
    · have h₀ := calcD (fun _ => 1)
      simp only [mul_one] at h₀
      linarith
    · rw [calcD]
      linarith only [ha]
    · unfold pair
      rw [calcD, calcD, calcD, calcD]
      simp only [max_self, max_eq_right hij, max_eq_right hik, max_eq_right hjk,
        max_eq_left hij, max_eq_left hik, max_eq_left hjk]
      linarith only [mul_nonneg (sq_nonneg a) (sub_nonneg.mpr hij),
        mul_nonneg (sq_nonneg (1 - a)) (sub_nonneg.mpr hjk)]

private lemma reduce (h : ℝ → ℝ) (x : ι → ℝ) (hs : 2 < s.card)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hsum : ∑ i ∈ s, p i = 1) :
    ∃ q : ι → ℝ, (∀ i ∈ s, 0 ≤ q i) ∧ (∑ i ∈ s, q i) = 1 ∧
      (∑ i ∈ s, q i * h (x i)) = (∑ i ∈ s, p i * h (x i)) ∧
      pair s x q q ≤ pair s x p p ∧ ∃ i ∈ s, q i = 0 := by
  by_cases hz : ∃ i ∈ s, p i = 0
  · exact ⟨p, hp, hsum, rfl, le_rfl, hz⟩
  push Not at hz
  obtain ⟨d, ht, hh, hq, hn⟩ := direction h x hs
  obtain ⟨e, he, heh, hen, hed⟩ := orient s x p d h ht hh hq hn
  obtain ⟨t, ht, htpos, htz⟩ := step (fun i hi => lt_of_le_of_ne (hp i hi) (hz i hi).symm) hen
  refine ⟨fun i => p i + t * e i, htpos, ?_, ?_, hed t ht, htz⟩
  · rw [sum_add_distrib, ← mul_sum, he, mul_zero, add_zero, hsum]
  · simp only [add_mul, mul_assoc, sum_add_distrib, ← mul_sum, heh, mul_zero, add_zero]

/-- Collapse a law to two atoms while preserving the mean of an arbitrary
observable and not increasing the expected maximum of two iid samples. -/
theorem reduce_to_two (h : ℝ → ℝ) (s : Finset ι) (x p : ι → ℝ)
    (hx : ∀ i ∈ s, x i ∈ Set.Ioc (0 : ℝ) 1)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hs : ∑ i ∈ s, p i = 1) :
    ∃ a b t : ℝ, 0 < a ∧ a ≤ b ∧ b ≤ 1 ∧ 0 ≤ t ∧ t ≤ 1 ∧
      t * h a + (1-t) * h b = ∑ i ∈ s, p i * h (x i) ∧
      b - t^2 * (b-a) ≤ ∑ i ∈ s, ∑ j ∈ s, p i * p j * max (x i) (x j) := by
  rw [← pair_eq]
  induction s using Finset.strongInductionOn generalizing p with
  | _ s ih =>
    rcases le_or_gt s.card 2 with hc | hc
    · rcases Nat.eq_zero_or_pos s.card with hz | hz
      · simp [card_eq_zero.mp hz] at hs
      by_cases he : s.card = 1
      · obtain ⟨i, rfl⟩ := card_eq_one.mp he
        simp only [sum_singleton] at hs
        have hi := hx i (mem_singleton_self _)
        refine ⟨x i, x i, 1, hi.1, le_rfl, hi.2, zero_le_one, le_rfl, ?_, ?_⟩ <;>
          simp [pair, hs]
      obtain ⟨i, j, hij, hpair, hle⟩ :
          ∃ i j, i ≠ j ∧ s = {i,j} ∧ x i ≤ x j := by
        obtain ⟨i, j, hne, hpair⟩ := card_eq_two.mp (show s.card = 2 by omega)
        rcases le_total (x i) (x j) with h | h
        · exact ⟨i, j, hne, hpair, h⟩
        · exact ⟨j, i, hne.symm, hpair.trans (pair_comm ..), h⟩
      have hi : i ∈ s := by simp [hpair]
      have hj : j ∈ s := by simp [hpair]
      have hpj := hp j hj
      simp [hpair, hij] at hs
      refine ⟨x i, x j, p i, (hx i hi).1, hle, (hx j hj).2, hp i hi, by linarith, ?_, ?_⟩
      · simp [hpair, hij, show p j = 1 - p i by linarith]
      · apply le_of_eq
        simp [pair, hpair, hij, max_eq_right hle, max_eq_left hle,
          show p j = 1 - p i by linarith]
        ring
    obtain ⟨q, hq, hsum, hmean, hpair, j, hj, hz⟩ := reduce h x hc hp hs
    have erase (f : ι → ℝ) :
        ∑ i ∈ s.erase j, q i * f i = ∑ i ∈ s, q i * f i := by
      simpa only [hz, zero_mul, add_zero] using sum_erase_add s (fun i => q i * f i) hj
    have hsum' : ∑ i ∈ s.erase j, q i = 1 := by
      simpa only [mul_one, hsum] using erase (fun _ => 1)
    have hpair' : pair (s.erase j) x q q = pair s x q q := by
      unfold pair
      rw [erase]
      exact sum_congr rfl fun i _ => congrArg (q i * ·) (erase _)
    have hi := ih (s.erase j) (erase_ssubset hj) q
      (fun i hi => hx i (mem_erase.mp hi).2) (fun i hi => hq i (mem_erase.mp hi).2) hsum'
    rw [hpair', erase, hmean] at hi
    obtain ⟨a,b,t,ha,hab,hb,ht,ht',he,hl⟩ := hi
    exact ⟨a,b,t,ha,hab,hb,ht,ht',he,hl.trans hpair⟩

end Mixture

/-- Scalar inequality (2) for independent samples from a finite law, assuming
only that h is antitone and satisfies the inequality on two-point laws. -/
theorem mixture {h : ℝ → ℝ} (anti : AntitoneOn h (Set.Ioc 0 1))
    (two : ∀ a b t : ℝ, 0 < a → a ≤ b → b ≤ 1 → 0 ≤ t → t ≤ 1 →
      h (b - t^2 * (b - a)) ≤ t * h a + (1 - t) * h b)
    {ι : Type*} (s : Finset ι) (x p : ι → ℝ)
    (hx : ∀ i ∈ s, x i ∈ Set.Ioc (0 : ℝ) 1)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hs : ∑ i ∈ s, p i = 1) :
    h (∑ i ∈ s, ∑ j ∈ s, p i * p j * max (x i) (x j)) ≤ ∑ i ∈ s, p i * h (x i) := by
  obtain ⟨a,b,t,ha,hab,hb,ht,ht',he,hl⟩ := Mixture.reduce_to_two h s x p hx hp hs
  rw [← Mixture.pair_eq] at hl ⊢
  have hm := Mixture.pair_mem hx hp hs
  have ha' : a ≤ b - t^2 * (b-a) := by
    linarith only [mul_le_mul_of_nonneg_right (pow_le_one₀ ht ht' (n := 2)) (sub_nonneg.mpr hab)]
  exact (anti ⟨ha.trans_le ha', hl.trans hm.2⟩ hm hl).trans
    ((two a b t ha hab hb ht ht').trans_eq he)

end
end KiwiLean.P6a
