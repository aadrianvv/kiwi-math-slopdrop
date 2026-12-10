import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! # Ku's torus conjectures (Wave 20.8)

The fibers of the four coordinate functions are the horizontal, vertical and
two diagonal line families on the square torus. A two-hit set consists of holes.
-/
namespace KiwiLean.Wave20_8
open Finset

inductive Direction | row | col | plus | minus
  deriving DecidableEq

abbrev Point (n : ℕ) := ZMod n × ZMod n

def level {n : ℕ} (d : Direction) (p : Point n) : ZMod n :=
  match d with
  | .row => p.1
  | .col => p.2
  | .plus => p.1 + p.2
  | .minus => p.1 - p.2

def hits {n : ℕ} (A : Finset (Point n)) (d : Direction) (i : ZMod n) : ℕ :=
  (A.filter fun p => level d p = i).card

def TwoHit {n : ℕ} (A : Finset (Point n)) : Prop := ∀ d i, 2 ≤ hits A d i

private lemma sum_hits {n} [NeZero n] (A : Finset (Point n)) (d : Direction) :
    ∑ i, hits A d i = A.card :=
  (card_eq_sum_card_fiberwise (s := A) (t := univ) (f := level d) (fun _ _ => mem_univ _)).symm

private lemma unique_excess {n} [NeZero n] {A : Finset (Point n)} (hA : TwoHit A)
    (hc : A.card = 2*n+1) (d : Direction) :
    ∃ a : ZMod n, ∀ i, hits A d i = 2 + if i = a then 1 else 0 := by
  let f (i : ZMod n) := hits A d i - 2
  have hf (i) : hits A d i = 2 + f i := by have := hA d i; dsimp [f]; omega
  have hs := sum_hits A d
  simp only [hf, sum_add_distrib, sum_const, card_univ, ZMod.card, smul_eq_mul, hc] at hs
  have h1 : ∑ i, f i = 1 := by omega
  obtain ⟨a,ha⟩ : ∃ a, f a ≠ 0 := by
    by_contra! h
    simp [h] at h1
  have hsplit := add_sum_erase univ f (mem_univ a)
  rw [h1] at hsplit
  have hzero : ∑ i ∈ univ.erase a, f i = 0 := by omega
  refine ⟨a, fun i => ?_⟩
  rw [hf]
  split_ifs with e
  · subst i; omega
  · have hi := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hzero i (by simp [e])
    rw [hi]

private lemma moment {n} [NeZero n] {A : Finset (Point n)} (d : Direction) (a : ZMod n)
    (ha : ∀ i, hits A d i = 2 + if i = a then 1 else 0) (g : ZMod n → ZMod n) :
    ∑ p ∈ A, g (level d p) = 2 * ∑ i, g i + g a := by
  rw [← sum_fiberwise A (level d) (fun p => g (level d p))]
  have fiber (i) : ∑ p ∈ A.filter (fun p => level d p = i), g (level d p) =
      2 * g i + if i = a then g i else 0 := by
    rw [sum_congr rfl (fun p hp => congrArg g (mem_filter.mp hp).2), sum_const]
    change hits A d i • g i = _
    rw [ha]
    split_ifs <;> simp; ring
  simp only [fiber, sum_add_distrib, ← mul_sum, sum_ite_eq', mem_univ, ite_true]

private lemma first_moment {n} [NeZero n] : 2 * ∑ i : ZMod n, i = 0 := by
  have h := Equiv.sum_comp (Equiv.neg (ZMod n)) (fun i => i)
  simp at h
  rw [sum_neg_distrib] at h
  linear_combination -h

private lemma square_sum (m : ℕ) :
    4 * ∑ i ∈ range (3*m), (i : ℤ)^2 = (3*m : ℤ)*(12*m^2-6*m) + 2*m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ]
    simp only [sum_range_succ, Nat.cast_succ, Nat.cast_mul]
    linear_combination ih

private lemma fin_cast (n : ℕ) [NeZero n] (i : Fin n) :
    (i.val : ZMod n) = ZMod.finEquiv n i := by
  cases n with
  | zero => exact (Fin.elim0 i)
  | succ n => exact ZMod.natCast_zmod_val (n := n+1) i

private lemma square_obstruction {n : ℕ} [NeZero n] (h3 : 3 ∣ n) :
    4 * ∑ i : ZMod n, i^2 ≠ 0 := by
  obtain ⟨m,rfl⟩ := h3
  have hpos := NeZero.ne (3*m)
  have key : (∑ i : ZMod (3*m), i^2) = ∑ i ∈ range (3*m), (i : ZMod (3*m))^2 := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply Eq.symm
    apply Fintype.sum_equiv (ZMod.finEquiv _).toEquiv
    intro i
    rw [fin_cast]
    rfl
  have hz := congrArg (Int.castRingHom (ZMod (3*m))) (square_sum m)
  simp only [map_mul, map_ofNat, map_sum, map_pow, map_add, map_sub, map_natCast] at hz
  intro h
  rw [key] at h
  have hn : ((3*m : ℕ) : ZMod (3*m)) = 0 := ZMod.natCast_self _
  push_cast at hn
  have h2 : ((2*m : ℕ) : ZMod (3*m)) = 0 := by
    push_cast
    rw [hn,zero_mul,zero_add,h] at hz
    exact hz.symm
  have hd := (ZMod.natCast_eq_zero_iff _ _).mp h2
  have := Nat.le_of_dvd (show 0 < 2*m by omega) hd
  omega

private theorem no_one_excess {n} [NeZero n] (h3 : 3 ∣ n) {A : Finset (Point n)}
    (hA : TwoHit A) (hc : A.card = 2*n+1) : False := by
  let excess (d : Direction) := Classical.choose (unique_excess hA hc d)
  have hm (d : Direction) := moment d (excess d) (Classical.choose_spec (unique_excess hA hc d))
  have first (d) : ∑ p ∈ A, level d p = excess d := by
    simpa [first_moment] using hm d id
  have ep : excess .plus = excess .row + excess .col := by
    simp only [← first, level, sum_add_distrib]
  have em : excess .minus = excess .row - excess .col := by
    simp only [← first, level, sum_sub_distrib]
  have alg : ∑ p ∈ A, (level .plus p ^ 2 + level .minus p ^ 2) =
      ∑ p ∈ A, (2 * level .row p ^ 2 + 2 * level .col p ^ 2) := by
    apply sum_congr rfl
    intro p _
    unfold level
    ring
  simp only [sum_add_distrib, ← mul_sum] at alg
  have second (d) := hm d (fun t => t^2)
  simp only [second,ep,em] at alg
  apply square_obstruction h3
  linear_combination -alg

/-- A set hitting every axis-parallel and diagonal line twice has at least
2n+2 points on a torus whose positive side length is divisible by three. -/
theorem two_hit_lower_bound {n} [NeZero n] (h3 : 3 ∣ n) (A : Finset (Point n))
    (ha : TwoHit A) : 2*n+2 ≤ A.card := by
  by_contra! h
  have hn := NeZero.ne n
  have hsize : 2*n+1 ≤ (univ : Finset (Point n)).card := by
    simp only [card_univ,Fintype.card_prod,ZMod.card]
    obtain ⟨m,rfl⟩ := h3
    have : 1 ≤ m := by omega
    nlinarith
  obtain ⟨B,hab,_,hc⟩ := exists_subsuperset_card_eq (subset_univ A) (by omega : A.card ≤ 2*n+1) hsize
  apply no_one_excess h3 (A := B) _ hc
  intro d i
  exact (ha d i).trans (card_le_card (filter_subset_filter _ hab))

/-- Ku's Conjecture 5.3, in its stated four-line-family formulation. -/
theorem ku_conjecture_5_3 {n} [NeZero n] (h3 : 3 ∣ n) :
    ¬ ∃ A : Finset (Point n), ∀ d i, hits A d i = 2 := by
  rintro ⟨A,h⟩
  have lb := two_hit_lower_bound h3 A fun d i => (h d i).ge
  have hc := sum_hits A .row
  simp only [h,sum_const,card_univ,ZMod.card,smul_eq_mul] at hc
  omega

/-- Fourteen holes on the six-by-six torus. -/
def sixHoles : Finset (Point 6) :=
  {(0,0),(0,4),(1,2),(1,3),(2,0),(2,1),(3,4),(3,5),(4,1),(4,3),
   (5,0),(5,1),(5,2),(5,5)}

/-- This witness refutes Ku's Conjecture 5.4 and attains the lower bound. -/
theorem six_torus_optimum :
    TwoHit sixHoles ∧ sixHoles.card = 14 ∧
      (∀ A : Finset (Point 6), TwoHit A → sixHoles.card ≤ A.card) ∧
      (univ \ sixHoles).card = 22 := by
  have hc : sixHoles.card = 14 := by decide +kernel
  refine ⟨?_,hc,?_,by decide +kernel⟩
  · intro d
    cases d <;> decide +kernel
  · intro A h
    rw [hc]
    exact two_hit_lower_bound (by decide : 3 ∣ 6) A h

/-- Negation of the universal nonexistence assertion of Conjecture 5.4. -/
theorem ku_conjecture_5_4_false :
    ¬ (∀ n : ℕ, 0 < n → 3 ∣ n →
      ¬ ∃ A : Finset (Point n), A.card ≤ 2*n+2 ∧ TwoHit A) := by
  intro h
  exact h 6 (by decide) (by decide) ⟨sixHoles, six_torus_optimum.2.1.le, six_torus_optimum.1⟩

#print axioms ku_conjecture_5_4_false
#print axioms two_hit_lower_bound
#print axioms ku_conjecture_5_3
#print axioms six_torus_optimum
end KiwiLean.Wave20_8
