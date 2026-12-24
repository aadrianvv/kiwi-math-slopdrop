import KiwiLean.R412.AdaptiveTape
import KiwiLean.R412.GuardBalls
import KiwiLean.R412.GuardNames
import KiwiLean.R412.RationalLimit

/-!
# R412: preflight and overload on an arbitrary guarded grid

This is independent of LP feasibility, the accuracy of the trial
and the truth of the geometric guesses. Static edge-cut names must
be legitimate; all numerical premises are tested explicitly.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 600000
namespace KiwiLean.R412.Perturbation.Exact
open Tuples PrivateGrid Shifts.Exact

structure Bins (X E A : Type*) where
  names : A → Name X E
  width : A → ℚ
  S : Signals X E
  aux : Finset X
  d : X → X → ℚ
  w : A → X → ℚ
  C : ℚ
  B : ℚ
  limit : ℚ

namespace Bins
variable {X E A : Type*} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E]
    [Fintype A] (Z : Bins X E A) {l M k : ℕ}

def permit (l M k : ℕ) := decide
  (1 ≤ Z.C ∧ 0 < Z.B ∧
   (∀ x y, Z.d x y ≤ 2^l) ∧
   ∀ i, 1 ≤ Z.width i ∧ (∀ f, 0 ≤ ((Z.names i).cuts Z.S).cost f) ∧
     (∀ x, 0 ≤ Z.w i x ∧ Z.w i x ≤ Z.B) ∧
     (∀ x y, Z.d x y ≤ 24*(M*Z.C)*k*Z.width i) ∧
     verifyBalls Z.d (Z.w i) (Z.width i) Z.B = true)

def share (c : Paint X l M) (i : A) :=
  (Z.names i).sharingSafe Z.S Z.aux Z.C Z.d c (Z.width i) (k := k)

def crowded (c : Paint X l M) (σ : Slots X E l M → Fin k) :=
  Perturbation.Exact.over Z.w (Z.share c) Z.limit σ

theorem retry [Nonempty E] [Nonempty X] [NeZero k]
    (h : ∀ i, (Z.names i).Legal) (hp : Z.permit l M k = true)
    (ht : (Z.limit:ℝ) = 4*budget (M*Z.C) Z.B l (Fintype.card A) (Fintype.card X) Z.aux.card)
    {D : PseudoMetricSpace X} (hd : Scores Z.d D) (W : Series D l M) :
    prob (fun σ : Slots X E l M → Fin k => Z.crowded W.color σ = true) ≤ 1/2 := by
  let _ : NeZero M := ⟨W.pos.ne'⟩
  let R := fun i σ x y => Z.share W.color i (k := k) σ x y = true
  let w := fun i x => (Z.w i x:ℝ)
  let r := fun i => (Z.width i:ℝ)
  have he : (fun σ : Slots X E l M → Fin k => Z.crowded W.color σ = true) =
      overload w R (4*budget (M*Z.C) Z.B l (Fintype.card A) (Fintype.card X) Z.aux.card) := by
    rw [← ht]
    exact funext fun _ => propext (over_iff (w := Z.w) (R := Z.share W.color)
      (fun _ _ => rfl) (fun _ _ _ _ => Iff.rfl) _ _)
  rw [he]
  rw [permit,decide_eq_true_iff] at hp
  obtain ⟨hc,hB,hl,hi⟩ := hp
  have hc' : 1 ≤ (Z.C:ℝ) := by exact_mod_cast hc
  have hB' : 0 < (Z.B:ℝ) := by exact_mod_cast hB
  have hr (i : A) : 1 ≤ r i := by unfold r; exact_mod_cast (hi i).1
  have h₂ (x y : X) : pdist D x y ≤ 2^l := by rw [← hd]; exact_mod_cast hl x y
  have h₃ (i : A) : Clustered (R i) ∧ StarTest (pdist D) Z.aux ((M:ℝ)*Z.C) (r i) (R i) :=
    (h i).guaranteed Z.S hd W Z.aux hc' (hr i) (hi i).2.1 (NeZero.pos _) h₂
  refine (rejection_ratio _ ?_).2
  refine weighted_bins (NeZero.pos k) (pdist D) Z.aux w R r
    (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans hc')) hB'
    (fun i => zero_lt_one.trans_le (hr i)) ?_ ?_ (fun i => (h₃ i).1) (fun i => (h₃ i).2)
    ?_ ?_ l (fun i x y => (h₂ x y).trans (le_mul_of_one_le_right (by positivity) (hr i)))
  · exact fun i x => Rat.cast_nonneg.mpr ((hi i).2.2.1 x).1
  · exact fun i x => Rat.cast_le.mpr ((hi i).2.2.1 x).2
  · intro i x y
    rw [← hd]
    unfold r
    exact_mod_cast (hi i).2.2.2.1 x y
  intro i
  exact (verifyBalls_iff hd (fun _ => rfl) (pdist_zero D)
    (zero_le_one.trans (hi i).1) hB.le).mp (hi i).2.2.2.2

#print axioms retry
end Bins
end KiwiLean.R412.Perturbation.Exact
