import Mathlib.Data.List.Forall2
import Mathlib.Tactic.IntervalCases
import KiwiLean.AuditC3FastLowTrial
import KiwiLean.AuditC3TableTrial

namespace KiwiLean.AuditC3
set_option maxHeartbeats 1500000
open Finset

def lowAlphabet : List ℕ := [2,3,4,5,6,7,8,9,10,40,41]

def lowCostFast (d c : ℕ) : ℚ :=
  if c=41 then (Icc 11 39).inf' (by simp) (fastCost d) else fastCost d c

theorem lowCostFast_spec (d c : ℕ) : lowCostFast d c = lowCost concreteTable d c := by
  simp only [lowCostFast, lowCost, fastCost_spec]

def minEnvelope (last : ℕ) : ℕ := if last ≤ 10 then max last 2 else 11
def maxEnvelope (last : ℕ) : ℕ := if last ≤ 40 then 40 else 11

def minAllowedCost (d last : ℕ) : ℚ :=
  ((lowAlphabet.filter (last ≤ ·)).map (lowCostFast d)).foldl min (lowCostFast d 41)

def lowPrefixUpper (d l k : ℕ) (pre : List ℕ) (last : ℕ) : ℚ :=
  let v := pre.map envelopeDegree
  (l:ℚ)/2+1 - failureBeta l 0 (v ++ List.replicate k (minEnvelope last)) +
    (if l=0 then failureBeta 0 d
      ((v ++ List.replicate k (maxEnvelope last)).map (·-1)) else 0)

def lowPrefixBudget (d l k : ℕ) (pre : List ℕ) (last : ℕ) : ℚ :=
  sharpRat*(l+1)+(pre.map (lowCostFast d)).sum+k*minAllowedCost d last

def lowPrefixCheck (d l : ℕ) : (k : ℕ) → List ℕ → ℕ → Bool
  | k, pre, last =>
    if lowPrefixUpper d l k pre last < lowPrefixBudget d l k pre last then true
    else match k with
    | 0 => decide (lowPrefixUpper d l 0 pre last ≤ lowPrefixBudget d l 0 pre last ∧
        d=5 ∧ l=3 ∧ pre=[5,5])
    | k+1 => (lowAlphabet.filter (last ≤ ·)).all
        (fun c => lowPrefixCheck d l k (pre++[c]) c)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem testHard : lowPrefixCheck 8 0 8 [] 2 = true := by decide +kernel

#print axioms testHard

theorem mem_lowAlphabet (c : ℕ) : c ∈ lowAlphabet ↔ LowCode c := by
  simp [lowAlphabet, LowCode]
  omega

private theorem envelopes_ok {c last : ℕ} (h : LowCode c) (hlast : last ≤ c) :
    minEnvelope last ≤ envelopeDegree c ∧ envelopeDegree c ≤ maxEnvelope last := by
  unfold LowCode at h
  unfold minEnvelope maxEnvelope envelopeDegree
  split_ifs at * <;> omega

private theorem foldCost_le_init (t : List ℚ) (a : ℚ) : t.foldl min a ≤ a := by
  induction t generalizing a with
  | nil => exact le_rfl
  | cons x xs ih => exact (ih (min a x)).trans (min_le_left _ _)

private theorem foldCost_le_member (t : List ℚ) (a b : ℚ) (hb : b ∈ t) :
    t.foldl min a ≤ b := by
  induction t generalizing a with
  | nil => simp at hb
  | cons x xs ih =>
    rcases List.mem_cons.mp hb with rfl | hb
    · exact (foldCost_le_init xs (min a b)).trans (min_le_right _ _)
    · exact ih (min a x) hb

private theorem minAllowedCost_le {c last : ℕ} (d : ℕ) (h : LowCode c) (hlast : last ≤ c) :
    minAllowedCost d last ≤ lowCostFast d c := by
  unfold minAllowedCost
  apply foldCost_le_member
  apply List.mem_map.mpr
  exact ⟨c, List.mem_filter.mpr ⟨(mem_lowAlphabet c).2 h, decide_eq_true hlast⟩, rfl⟩

private theorem replicateLo (r : List ℕ) (last : ℕ)
    (hr : ∀ c ∈ r, LowCode c ∧ last ≤ c) :
    List.Forall₂ (· ≤ ·) (List.replicate r.length (minEnvelope last)) (r.map envelopeDegree) := by
  induction r with
  | nil => exact List.Forall₂.nil
  | cons c cs ih =>
    have hh := hr c (by simp)
    exact List.Forall₂.cons (envelopes_ok hh.1 hh.2).1
      (ih (fun c h => hr c (List.mem_cons_of_mem _ h)))

private theorem replicateHi (r : List ℕ) (last : ℕ)
    (hr : ∀ c ∈ r, LowCode c ∧ last ≤ c) :
    List.Forall₂ (· ≤ ·) (r.map envelopeDegree) (List.replicate r.length (maxEnvelope last)) := by
  induction r with
  | nil => exact List.Forall₂.nil
  | cons c cs ih =>
    have hh := hr c (by simp)
    exact List.Forall₂.cons (envelopes_ok hh.1 hh.2).2
      (ih (fun c h => hr c (List.mem_cons_of_mem _ h)))

private theorem forall₂_le_refl (s : List ℕ) : List.Forall₂ (· ≤ ·) s s := by
  induction s with
  | nil => exact List.Forall₂.nil
  | cons a s ih => exact ih.cons le_rfl

theorem lowPrefixUpper_spec (d l : ℕ) (pre t : List ℕ) (last : ℕ)
    (ht : ∀ c ∈ t, LowCode c ∧ last ≤ c) :
    exactGroupFast d l ((pre++t).map envelopeDegree) ≤ lowPrefixUpper d l t.length pre last := by
  let r := pre.map envelopeDegree
  let a := r ++ List.replicate t.length (minEnvelope last)
  let b := r ++ List.replicate t.length (maxEnvelope last)
  have hlo : List.Forall₂ (· ≤ ·) a (r ++ t.map envelopeDegree) :=
    List.rel_append (forall₂_le_refl r) (replicateLo t last ht)
  have hhi : List.Forall₂ (· ≤ ·) (r ++ t.map envelopeDegree) b :=
    List.rel_append (forall₂_le_refl r) (replicateHi t last ht)
  rw [List.map_append]
  exact low_group_envelope d l hlo hhi

private theorem sum_allowedCost_ge (d last : ℕ) (t : List ℕ)
    (ht : ∀ c ∈ t, LowCode c ∧ last ≤ c) :
    (t.length:ℚ)*minAllowedCost d last ≤ (t.map (lowCostFast d)).sum := by
  induction t with
  | nil => simp
  | cons c cs ih =>
    have h := ht c (by simp)
    have h₀ := minAllowedCost_le d h.1 h.2
    have h₁ := ih (fun c h => ht c (List.mem_cons_of_mem _ h))
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.map_cons, List.sum_cons]
    linarith

theorem lowPrefixBudget_spec (d l : ℕ) (pre t : List ℕ) (last : ℕ)
    (ht : ∀ c ∈ t, LowCode c ∧ last ≤ c) :
    lowPrefixBudget d l t.length pre last ≤ sharpRat*(l+1)+((pre++t).map (lowCostFast d)).sum := by
  unfold lowPrefixBudget
  rw [List.map_append, List.sum_append, ← add_assoc]
  exact add_le_add_right (sum_allowedCost_ge d last t ht) _

#print axioms lowPrefixUpper_spec
#print axioms lowPrefixBudget_spec

theorem lowPrefixCheck_sound (d l k : ℕ) (pre : List ℕ) (last : ℕ)
    (hc : lowPrefixCheck d l k pre last = true) (t : List ℕ) (htlen : t.length = k)
    (ht : ∀ c ∈ t, LowCode c ∧ last ≤ c) (hs : t.Pairwise (· ≤ ·)) :
    let value := exactGroupFast d l ((pre++t).map envelopeDegree)
    let budget := sharpRat*(l+1)+((pre++t).map (lowCostFast d)).sum
    value ≤ budget ∧ (value = budget → d=5 ∧ l=3 ∧ pre++t=[5,5]) := by
  induction k generalizing pre last t with
  | zero =>
    have ht0 : t = [] := List.length_eq_zero_iff.mp htlen
    subst t
    rw [lowPrefixCheck] at hc
    split at hc
    · rename_i h
      have hh := (lowPrefixUpper_spec d l pre [] last ht).trans_lt
        (h.trans_le (lowPrefixBudget_spec d l pre [] last ht))
      exact ⟨hh.le, fun he => (hh.ne he).elim⟩
    · obtain ⟨hle, he⟩ := of_decide_eq_true hc
      simpa only [lowPrefixUpper, lowPrefixBudget, List.replicate_zero, List.append_nil,
        Nat.cast_zero, zero_mul, add_zero, exactGroupFast] using
        (show _ ∧ (_ → _) from ⟨hle, fun _ => he⟩)
  | succ k ih =>
    rw [lowPrefixCheck] at hc
    split at hc
    · rename_i h
      have hu := lowPrefixUpper_spec d l pre t last ht
      have hb := lowPrefixBudget_spec d l pre t last ht
      rw [htlen] at hu hb
      have hh := hu.trans_lt (h.trans_le hb)
      exact ⟨hh.le, fun he => (hh.ne he).elim⟩
    · cases t with
      | nil => simp at htlen
      | cons c t =>
        have hmem : c ∈ lowAlphabet.filter (last ≤ ·) :=
          List.mem_filter.mpr ⟨(mem_lowAlphabet c).2 (ht c (by simp)).1,
            decide_eq_true (ht c (by simp)).2⟩
        have hrec := List.all_eq_true.mp hc c hmem
        obtain ⟨hs₁, hs₂⟩ := List.pairwise_cons.mp hs
        have ht' (a : ℕ) (ha : a ∈ t) : LowCode a ∧ c ≤ a :=
          ⟨(ht a (List.mem_cons_of_mem _ ha)).1, hs₁ a ha⟩
        have hlen : t.length = k := by simpa using htlen
        simpa only [List.append_assoc, List.singleton_append] using
          ih (pre++[c]) c hrec t hlen ht' hs₂

#print axioms lowPrefixCheck_sound
end KiwiLean.AuditC3
