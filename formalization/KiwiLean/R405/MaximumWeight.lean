import Mathlib.Data.Set.Card
import Mathlib.Data.Nat.Find
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Logic.Function.Iterate

/-! # R405: a largest compatible weight

A bounded number of marked points per weight does not alone give a common finite
support or control their ramification orders. Directedness first provides a single
maximal support. For each of its points choose a backward iterate outside it;
compatibility bounds *all* possible weights at the point by the same positive integer.
A final bounded maximization gives the largest element for divisibility, not merely
a maximal one. -/

namespace KiwiLean.R405
open Set

/-- The nontrivially marked points. Every actual weight is positive. -/
def marks {X : Type*} (w : X → ℕ) : Set X := {x | w x ≠ 1}

/-- Comparisons in the orbifold enlargement are by divisibility, not by size. -/
def WeightDvd {X : Type*} (u v : X → ℕ) : Prop := ∀ x, u x ∣ v x

/-- The local-degree inequality. -/
def Compatible {X : Type*} (g : X → X) (e u : X → ℕ) : Prop := ∀ x, u (g x) ∣ e x * u x

theorem compatible_lcm {X : Type*} {g : X → X} {e u v : X → ℕ}
    (hu : Compatible g e u) (hv : Compatible g e v) :
    Compatible g e (fun x => Nat.lcm (u x) (v x)) := by
  intro x
  exact Nat.lcm_dvd ((hu x).trans (Nat.mul_dvd_mul_left _ (Nat.dvd_lcm_left _ _)))
    ((hv x).trans (Nat.mul_dvd_mul_left _ (Nat.dvd_lcm_right _ _)))

private theorem marks_mono {X : Type*} {u v : X → ℕ} (h : WeightDvd u v) :
    marks u ⊆ marks v := by
  intro x hx h1
  apply hx
  exact Nat.dvd_one.mp (h1 ▸ h x)

private theorem attained_max {T : Type*} {A : Set T} (hA : A.Nonempty)
    (s : T → ℕ) {B : ℕ} (hb : ∀ a ∈ A, s a ≤ B) :
    ∃ a ∈ A, ∀ b ∈ A, s b ≤ s a := by
  classical
  let P (k : ℕ) : Prop := ∃ a ∈ A, s a = k
  obtain ⟨a, ha⟩ := hA
  have hp : P (Nat.findGreatest P B) :=
    Nat.findGreatest_spec (hb a ha) (show P (s a) from ⟨a, ha, rfl⟩)
  obtain ⟨b, hb', hbmax⟩ := hp
  refine ⟨b, hb', fun c hc => ?_⟩
  rw [hbmax]
  exact Nat.le_findGreatest (hb c hc) (show P (s c) from ⟨c, hc, rfl⟩)

/-- An infinite supply of compatible weights cannot move marks to indefinitely
many points if finite joins still satisfy the same support bound. -/
theorem common_marked_support {X : Type*} {A : Set (X → ℕ)} (hA : A.Nonempty)
    (hdir : ∀ u ∈ A, ∀ v ∈ A, ∃ w ∈ A, WeightDvd u w ∧ WeightDvd v w)
    (hf : ∀ u ∈ A, (marks u).Finite) {m : ℕ} (hm : ∀ u ∈ A, (marks u).ncard ≤ m) :
    ∃ b ∈ A, ∀ u ∈ A, marks u ⊆ marks b := by
  obtain ⟨b, hb, hmax⟩ := attained_max hA (fun u => (marks u).ncard) hm
  refine ⟨b, hb, fun u hu => ?_⟩
  obtain ⟨w, hw, hbw, huw⟩ := hdir b hb u hu
  have heq : marks b = marks w :=
    eq_of_subset_of_ncard_le (marks_mono hbw) (hmax w hw) (hf w hw)
  exact heq ▸ marks_mono huw

/-- A positive common multiple propagates through every iterated local-degree map. -/
theorem propagate_weight_cap {X : Type*} (g : X → X) (e : X → ℕ) (he : ∀ x, 0 < e x)
    {A : Set (X → ℕ)} (hc : ∀ u ∈ A, Compatible g e u) (x : X)
    (hx : ∃ B, 0 < B ∧ ∀ u ∈ A, u x ∣ B) (n : ℕ) :
    ∃ B, 0 < B ∧ ∀ u ∈ A, u ((g^[n]) x) ∣ B := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    obtain ⟨B, hB, hcap⟩ := ih
    refine ⟨e ((g^[n]) x) * B, Nat.mul_pos (he _) hB, fun u hu => ?_⟩
    rw [Function.iterate_succ_apply']
    exact (hc u hu _).trans (Nat.mul_dvd_mul_left _ (hcap u hu))

/-- The last enlargement argument of §3. The hypotheses are expressed for the
actual family, not in terms of an already constructed maximal element. -/
theorem largest_compatible_weight {X : Type*} (g : X → X) (e : X → ℕ)
    (he : ∀ x, 0 < e x) (hback : ∀ y : X, {x | ∃ n : ℕ, (g^[n]) x = y}.Infinite)
    {A : Set (X → ℕ)} (hA : A.Nonempty)
    (hdir : ∀ u ∈ A, ∀ v ∈ A, ∃ w ∈ A, WeightDvd u w ∧ WeightDvd v w)
    (hpos : ∀ u ∈ A, ∀ x, 0 < u x) (hc : ∀ u ∈ A, Compatible g e u)
    (hf : ∀ u ∈ A, (marks u).Finite) {m : ℕ} (hm : ∀ u ∈ A, (marks u).ncard ≤ m) :
    ∃ b ∈ A, ∀ u ∈ A, WeightDvd u b := by
  classical
  obtain ⟨q, hq, hcover⟩ := common_marked_support hA hdir hf hm
  have hout (x : X) (hx : x ∉ marks q) (u : X → ℕ) (hu : u ∈ A) : u x = 1 :=
    by_contra fun hh => hx (hcover u hu hh)
  have hbounded (y : X) : ∃ B, 0 < B ∧ ∀ u ∈ A, u y ∣ B := by
    have hnot : ¬ {x | ∃ n : ℕ, (g^[n]) x = y} ⊆ marks q :=
      fun h => hback y ((hf q hq).subset h)
    obtain ⟨x, ⟨n, hn⟩, hxo⟩ := Set.not_subset.mp hnot
    rw [← hn]
    exact propagate_weight_cap g e he hc x
      ⟨1, Nat.one_pos, fun u hu => (hout x hxo u hu) ▸ dvd_rfl⟩ n
  choose B hB hcap using hbounded
  let S := (hf q hq).toFinset
  have score_bound (u : X → ℕ) (hu : u ∈ A) : ∑ x ∈ S, u x ≤ ∑ x ∈ S, B x :=
    Finset.sum_le_sum fun x _ => Nat.le_of_dvd (hB x) (hcap x u hu)
  obtain ⟨b, hb, hbest⟩ := attained_max hA (fun u => ∑ x ∈ S, u x) score_bound
  refine ⟨b, hb, fun u hu x => ?_⟩
  by_cases hx : x ∈ S
  · obtain ⟨w, hw, hbw, huw⟩ := hdir b hb u hu
    have hmono (z : X) : b z ≤ w z := Nat.le_of_dvd (hpos w hw z) (hbw z)
    have hval : b x = w x := by
      by_contra hne
      have hlt : ∑ z ∈ S, b z < ∑ z ∈ S, w z :=
        Finset.sum_lt_sum (fun z _ => hmono z) ⟨x, hx, lt_of_le_of_ne (hmono x) hne⟩
      exact (not_lt_of_ge (hbest w hw)) hlt
    rw [hval]
    exact huw x
  · have hnot : x ∉ marks q := by simpa [S] using hx
    rw [hout x hnot u hu]
    exact one_dvd _

#print axioms largest_compatible_weight
end KiwiLean.R405
