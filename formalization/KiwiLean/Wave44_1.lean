module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.Ring
@[expose] public section

/-! Wave 44.1: exact signs of the rectangle-partition Wronskian. -/

namespace KiwiLean.Wave44_1
open scoped BigOperators
attribute [local instance] Classical.propDecidable
variable {m a b : ℕ}

abbrev Word (m cap : ℕ) := Fin m → Fin (cap+1)
abbrev Pair (m a b : ℕ) := Word m a × Word m b

def top (p : Pair m a b) (i : Fin m) : ℕ := max (p.1 i).val (p.2 i).val
def bot (p : Pair m a b) (i : Fin m) : ℕ := min (p.1 i).val (p.2 i).val

def bond (p : Pair m a b) (i j : Fin m) : Prop :=
  i < j ∧ bot p i < top p j

def locked (p : Pair m a b) (i : Fin m) : Prop :=
  ∃ j, Relation.EqvGen (bond p) i j ∧ b < top p j

def ordered (p : Pair m a b) : Prop :=
  Antitone p.1 ∧ Antitone p.2

private theorem locked_edge (p : Pair m a b) {i j : Fin m} (h : bond p i j) :
    locked p i ↔ locked p j := by
  constructor
  · rintro ⟨k, hki, hk⟩
    exact ⟨k, Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (.rel _ _ h)) hki, hk⟩
  · rintro ⟨k,hkj,hk⟩
    exact ⟨k, Relation.EqvGen.trans _ _ _ (.rel _ _ h) hkj, hk⟩

private theorem sign_edge (p : Pair m a b) (hp : ordered p) {i j : Fin m} (hb : bond p i j) :
    ((p.2 i).val ≤ (p.1 i).val) ↔ ((p.2 j).val ≤ (p.1 j).val) := by
  have h1 := hp.1 hb.1.le
  have h2 := hp.2 hb.1.le
  change (p.1 j).val ≤ (p.1 i).val at h1
  change (p.2 j).val ≤ (p.2 i).val at h2
  obtain ⟨_, hlt⟩ := hb
  simp only [top, bot, max_def, min_def] at hlt
  split at hlt <;> split at hlt <;> omega

private theorem sign_equiv (p : Pair m a b) (hp : ordered p) {i j : Fin m}
    (h : Relation.EqvGen (bond p) i j) :
    ((p.2 i).val ≤ (p.1 i).val) ↔ ((p.2 j).val ≤ (p.1 j).val) := by
  induction h with
  | rel i j h => exact sign_edge p hp h
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ h1 h2 => exact h1.trans h2

private theorem sign_locked (p : Pair m a b) (hp : ordered p) {i : Fin m} (h : locked p i) :
    (p.2 i).val ≤ (p.1 i).val := by
  obtain ⟨j,hij,hj⟩ := h
  apply (sign_equiv p hp hij).mpr
  have hj' := (p.2 j).isLt
  simp only [top, max_def] at hj
  split at hj <;> omega

noncomputable def swapFree (hab : b ≤ a) (p : Pair m a b) : Pair m a b := by
  classical
  refine ⟨fun i => if locked p i then p.1 i else ⟨(p.2 i).val, by have := (p.2 i).isLt; omega⟩,
    fun i => if h : locked p i then p.2 i else ⟨(p.1 i).val, ?_⟩⟩
  have hx : ¬ b < top p i := fun hi => h ⟨i,.refl _,hi⟩
  have hh := le_max_left (p.1 i).val (p.2 i).val
  unfold top at hx
  omega

private theorem swap_top (hab : b ≤ a) (p : Pair m a b) (i : Fin m) :
    top (swapFree hab p) i = top p i := by
  classical
  by_cases h : locked p i
  · simp [top,swapFree,h]
  · simp [top,swapFree,h,max_comm]

private theorem swap_bot (hab : b ≤ a) (p : Pair m a b) (i : Fin m) :
    bot (swapFree hab p) i = bot p i := by
  classical
  by_cases h : locked p i
  · simp [bot,swapFree,h]
  · simp [bot,swapFree,h,min_comm]

private theorem swap_bond (hab : b ≤ a) (p : Pair m a b) :
    bond (swapFree hab p) = bond p := by
  funext i j
  simp [bond,swap_top,swap_bot]

private theorem swap_locked (hab : b ≤ a) (p : Pair m a b) (i : Fin m) :
    locked (swapFree hab p) i ↔ locked p i := by
  simp [locked,swap_bond,swap_top]

private theorem swap_val_left (hab : b ≤ a) (p : Pair m a b) (i : Fin m) :
    ((swapFree hab p).1 i).val = if locked p i then (p.1 i).val else (p.2 i).val := by
  classical
  by_cases h : locked p i <;> simp [swapFree,h]

private theorem swap_val_right (hab : b ≤ a) (p : Pair m a b) (i : Fin m) :
    ((swapFree hab p).2 i).val = if locked p i then (p.2 i).val else (p.1 i).val := by
  classical
  by_cases h : locked p i <;> simp [swapFree,h]

private theorem swap_involutive (hab : b ≤ a) : Function.Involutive (swapFree (m := m) hab) := by
  classical
  intro p
  apply Prod.ext <;> funext i <;> apply Fin.ext <;> by_cases h : locked p i <;>
    simp only [swap_val_left, swap_val_right, swap_locked, h, ite_true, ite_false]

private theorem swap_ordered (hab : b ≤ a) (p : Pair m a b) (hp : ordered p) :
    ordered (swapFree hab p) := by
  classical
  have aux1 (i) : bot p i ≤ ((swapFree hab p).1 i).val ∧
      ((swapFree hab p).1 i).val ≤ top p i := by
    by_cases h : locked p i <;> simp [swapFree,h,bot,top]
  have aux2 (i) : bot p i ≤ ((swapFree hab p).2 i).val ∧
      ((swapFree hab p).2 i).val ≤ top p i := by
    by_cases h : locked p i <;> simp [swapFree,h,bot,top]
  have ha (i j : Fin m) (hij : i < j) :
      ((swapFree hab p).1 j).val ≤ ((swapFree hab p).1 i).val ∧
      ((swapFree hab p).2 j).val ≤ ((swapFree hab p).2 i).val := by
    by_cases h : bond p i j
    · have hp1 := hp.1 hij.le
      have hp2 := hp.2 hij.le
      change (p.1 j).val ≤ (p.1 i).val at hp1
      change (p.2 j).val ≤ (p.2 i).val at hp2
      have hh := locked_edge p h
      by_cases hl : locked p i
      · simp [swapFree,hl,hh.mp hl,hp1,hp2]
      · simp [swapFree,hl,mt hh.mpr hl,hp1,hp2]
    · have hn : top p j ≤ bot p i := le_of_not_gt (fun hlt => h ⟨hij,hlt⟩)
      exact ⟨(aux1 j).2.trans (hn.trans (aux1 i).1), (aux2 j).2.trans (hn.trans (aux2 i).1)⟩
  refine ⟨?_,?_⟩
  · intro i j h
    rcases lt_or_eq_of_le h with h | rfl
    · exact (ha i j h).1
    · exact le_rfl
  · intro i j h
    rcases lt_or_eq_of_le h with h | rfl
    · exact (ha i j h).2
    · exact le_rfl

def total (p : Pair m a b) : ℕ := ∑ i, ((p.1 i).val + (p.2 i).val)
def imbalance (p : Pair m a b) : ℤ := ∑ i, ((p.1 i).val - (p.2 i).val : ℤ)

private theorem swap_total (hab : b ≤ a) (p : Pair m a b) :
    total (swapFree hab p) = total p := by
  classical
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : locked p i <;> simp [swapFree,h,add_comm]

private theorem pair_balance (hab : b ≤ a) (p : Pair m a b) (hp : ordered p) :
    0 ≤ imbalance p + imbalance (swapFree hab p) := by
  classical
  unfold imbalance
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_nonneg
  intro i _
  by_cases h : locked p i
  · have hh := sign_locked p hp h
    simp [swapFree,h]
    omega
  · simp [swapFree,h]


noncomputable def admissible (m a b t : ℕ) : Finset (Pair m a b) := by
  classical
  exact Finset.univ.filter fun p => ordered p ∧ total p = t

noncomputable def signedCoeff (m a b t : ℕ) : ℤ :=
  ∑ p ∈ admissible m a b t, imbalance p

private theorem swap_mem (hab : b ≤ a) {p : Pair m a b} {t : ℕ}
    (h : p ∈ admissible m a b t) : swapFree hab p ∈ admissible m a b t := by
  classical
  simp only [admissible, Finset.mem_filter, Finset.mem_univ, true_and] at *
  exact ⟨swap_ordered hab p h.1, (swap_total hab p).trans h.2⟩

private theorem sum_swap (hab : b ≤ a) (t : ℕ) :
    (∑ p ∈ admissible m a b t, imbalance (swapFree hab p)) = signedCoeff m a b t := by
  classical
  unfold signedCoeff
  refine Finset.sum_bij (fun p _ => swapFree hab p) (fun _ h => swap_mem hab h)
    (fun p _ q _ h => (swap_involutive hab).injective h)
    (fun q h => ⟨swapFree hab q, swap_mem hab h, swap_involutive hab q⟩)
    (fun _ _ => rfl)

private theorem pair_balance_formula (hab : b ≤ a) (p : Pair m a b) :
    imbalance p + imbalance (swapFree hab p) =
      ∑ i, if locked p i then 2 * ((p.1 i).val - (p.2 i).val : ℤ) else 0 := by
  classical
  unfold imbalance
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : locked p i <;> simp [swap_val_left,swap_val_right,h]; ring

private theorem pair_balance_pos (hab : b ≤ a) (p : Pair m a b) (hp : ordered p)
    {i : Fin m} (hi : b < top p i) : 0 < imbalance p + imbalance (swapFree hab p) := by
  classical
  rw [pair_balance_formula]
  apply Finset.sum_pos'
  · intro j _
    by_cases h : locked p j
    · have h' := sign_locked p hp h
      simp [h]
      omega
    · simp [h]
  · refine ⟨i, Finset.mem_univ _, ?_⟩
    have hl : locked p i := ⟨i,.refl _,hi⟩
    have hz := (p.2 i).isLt
    simp [hl]
    simp only [top,max_def] at hi
    split at hi <;> omega

theorem signedCoeff_nonneg (hab : b ≤ a) (t : ℕ) :
    0 ≤ signedCoeff m a b t := by
  classical
  have hh : 0 ≤ ∑ p ∈ admissible m a b t, (imbalance p + imbalance (swapFree hab p)) := by
    apply Finset.sum_nonneg
    intro p hp
    have hp' : ordered p ∧ total p = t := by simpa [admissible] using hp
    exact pair_balance hab p hp'.1
  rw [Finset.sum_add_distrib,sum_swap hab] at hh
  change 0 ≤ signedCoeff m a b t + signedCoeff m a b t at hh
  omega

theorem signedCoeff_pos_of_overflow (hab : b ≤ a) {t : ℕ} (p : Pair m a b)
    (hp : ordered p) (ht : total p = t) {i : Fin m} (hi : b < top p i) :
    0 < signedCoeff m a b t := by
  classical
  have hh : 0 < ∑ q ∈ admissible m a b t, (imbalance q + imbalance (swapFree hab q)) := by
    apply Finset.sum_pos'
    · intro q hq
      have hq' : ordered q ∧ total q = t := by simpa [admissible] using hq
      exact pair_balance hab q hq'.1
    · exact ⟨p, by simp [admissible,hp,ht], pair_balance_pos hab p hp hi⟩
  rw [Finset.sum_add_distrib,sum_swap hab] at hh
  change 0 < signedCoeff m a b t + signedCoeff m a b t at hh
  omega


def fill (m cap size : ℕ) : Word m cap :=
  fun i => ⟨min cap (size - i.val * cap), Nat.lt_succ_of_le (min_le_left _ _)⟩

private theorem fill_antitone (m cap size : ℕ) : Antitone (fill m cap size) := by
  intro i j h
  change min cap (size - j.val * cap) ≤ min cap (size - i.val * cap)
  exact min_le_min_left cap (Nat.sub_le_sub_left (Nat.mul_le_mul_right cap h) size)

private theorem fill_sum (m cap size : ℕ) (h : size ≤ m*cap) :
    (∑ i, ((fill m cap size i).val : ℤ)) = size := by
  change (∑ i : Fin m, ((min cap (size-i.val*cap) : ℕ) : ℤ)) = _
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => ((min cap (size-i*cap) : ℕ) : ℤ)) m]
  have hid (i : ℕ) :
      ((min cap (size-i*cap) : ℕ) : ℤ) =
        ((size-i*cap : ℕ) : ℤ) - ((size-(i+1)*cap : ℕ) : ℤ) := by
    rw [Nat.succ_mul, min_def]
    split <;> omega
  simp_rw [hid]
  have ht := Finset.sum_range_sub' (fun i => ((size-i*cap : ℕ) : ℤ)) m
  rw [ht]
  simp [Nat.sub_eq_zero_of_le h]

private theorem overflow_pair (hm : 0 < m) (hab : b < a) {t : ℕ}
    (ht1 : b+1 ≤ t) (ht2 : t ≤ m*(a+b)) :
    ∃ p : Pair m a b, ordered p ∧ total p = t ∧ ∃ i, b < top p i := by
  let k := min t (m*a)
  let p : Pair m a b := (fill m a k, fill m b (t-k))
  have hk1 : k ≤ m*a := min_le_right _ _
  have hk2 : t-k ≤ m*b := by
    dsimp [k]
    rw [Nat.mul_add] at ht2
    rw [min_def]
    split <;> omega
  have hk3 : k ≤ t := min_le_left _ _
  have hk4 : b < k := by
    have ha : a ≤ m*a := by
      simpa using Nat.mul_le_mul_right a (Nat.succ_le_of_lt hm)
    exact lt_min (by omega) (hab.trans_le ha)
  have heq : total p = t := by
    have h1 := fill_sum m a k hk1
    have h2 := fill_sum m b (t-k) hk2
    simp only [← Nat.cast_sum] at h1 h2
    unfold total
    rw [Finset.sum_add_distrib]
    dsimp [p]
    omega
  refine ⟨p, ⟨fill_antitone .., fill_antitone ..⟩, heq, ⟨0,hm⟩, ?_⟩
  have h : b < (p.1 ⟨0,hm⟩).val := by
    change b < min a (k-0*a)
    simpa using lt_min hab hk4
  exact h.trans_le (le_max_left _ _)

private theorem total_upper (p : Pair m a b) : total p ≤ m*(a+b) := by
  unfold total
  have hh : (∑ i : Fin m, ((p.1 i).val + (p.2 i).val)) ≤ ∑ _i : Fin m, (a+b) := by
    apply Finset.sum_le_sum
    intro i _
    have h1 := (p.1 i).isLt
    have h2 := (p.2 i).isLt
    omega
  simpa using hh

private theorem pair_balance_zero_of_small (hab : b ≤ a) (p : Pair m a b)
    (ht : total p ≤ b) : imbalance p + imbalance (swapFree hab p) = 0 := by
  classical
  rw [pair_balance_formula]
  apply Finset.sum_eq_zero
  intro j _
  have hn : ¬locked p j := by
    rintro ⟨i,_,hi⟩
    have hh : (p.1 i).val + (p.2 i).val ≤ total p :=
      Finset.single_le_sum (f := fun i => (p.1 i).val + (p.2 i).val)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
    simp only [top,max_def] at hi
    split at hi <;> omega
  simp [hn]

theorem signedCoeff_zero_of_small (hab : b ≤ a) (t : ℕ) (ht : t ≤ b) :
    signedCoeff m a b t = 0 := by
  classical
  have hh : (∑ p ∈ admissible m a b t, (imbalance p + imbalance (swapFree hab p))) = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    have hp' : ordered p ∧ total p = t := by simpa [admissible] using hp
    exact pair_balance_zero_of_small hab p (hp'.2 ▸ ht)
  rw [Finset.sum_add_distrib,sum_swap hab] at hh
  change signedCoeff m a b t + signedCoeff m a b t = 0 at hh
  omega

theorem signedCoeff_zero_of_large (t : ℕ) (ht : m*(a+b) < t) :
    signedCoeff m a b t = 0 := by
  classical
  have hempty : admissible m a b t = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    have hp' : ordered p ∧ total p = t := by simpa [admissible] using hp
    have hb := total_upper p
    omega
  simp [signedCoeff,hempty]

theorem signedCoeff_pos_iff (hm : 0 < m) (hab : b < a) (t : ℕ) :
    0 < signedCoeff m a b t ↔ b+1 ≤ t ∧ t ≤ m*(a+b) := by
  constructor
  · intro h
    constructor
    · by_contra hn
      have hz := signedCoeff_zero_of_small (m := m) hab.le t (by omega)
      omega
    · by_contra hn
      have hz := signedCoeff_zero_of_large (m := m) (a := a) (b := b) t (by omega)
      omega
  · rintro ⟨h1,h2⟩
    obtain ⟨p,hp,ht,i,hi⟩ := overflow_pair hm hab h1 h2
    exact signedCoeff_pos_of_overflow hab.le p hp ht hi

#print axioms signedCoeff_pos_iff
#print axioms signedCoeff_zero_of_small
#print axioms signedCoeff_zero_of_large

open Polynomial
noncomputable def words (m cap : ℕ) : Finset (Word m cap) :=
  Finset.univ.filter Antitone

def size (x : Word m a) : ℕ := ∑ i, (x i).val

/-- Rectangle partitions, represented by at most m columns of height at most a,
    padded with zero columns. -/
noncomputable def rectangle (m a : ℕ) : Polynomial ℤ :=
  ∑ x ∈ words m a, monomial (size x) 1

noncomputable def wronskian (P Q : Polynomial ℤ) : Polynomial ℤ :=
  (X * derivative P) * Q - P * (X * derivative Q)

private theorem monomial_euler (k : ℕ) :
    X * derivative (monomial k (1:ℤ)) = monomial k (k:ℤ) := by
  cases k with
  | zero => simp
  | succ k =>
    rw [derivative_monomial]
    simp only [one_mul, Nat.succ_sub_one, X_mul_monomial]

theorem wronskian_coeff (m a b t : ℕ) :
    (wronskian (rectangle m a) (rectangle m b)).coeff t = signedCoeff m a b t := by
  classical
  unfold wronskian rectangle
  simp_rw [derivative_sum, Finset.mul_sum, Finset.sum_mul, monomial_euler,
    monomial_mul_monomial, mul_one, one_mul, coeff_sub, finsetSum_coeff, coeff_monomial]
  rw [← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  have hprod := Finset.sum_product (words m a) (words m b) (fun p =>
    (if size p.1 + size p.2 = t then (size p.1 : ℤ) else 0) -
    (if size p.1 + size p.2 = t then (size p.2 : ℤ) else 0))
  rw [← hprod]
  have hw : words m a ×ˢ words m b = Finset.univ.filter (ordered (m:=m) (a:=a) (b:=b)) := by
    ext p
    simp [words,ordered]
  rw [hw]
  unfold signedCoeff admissible
  rw [← Finset.filter_filter, Finset.sum_filter (fun p : Pair m a b => total p = t)]
  apply Finset.sum_congr rfl
  intro p _
  have ht : size p.1 + size p.2 = total p := by simp [size,total,Finset.sum_add_distrib]
  have hi : ((size p.1 : ℤ) - (size p.2 : ℤ)) = imbalance p := by
    simp [size,imbalance,Finset.sum_sub_distrib]
  rw [ht]
  split <;> simp_all

/-- Exact positive support of the Wronskian of two rectangle enumerators. -/
theorem wronskian_pos_iff (hm : 0 < m) (hab : b < a) (t : ℕ) :
    0 < (wronskian (rectangle m a) (rectangle m b)).coeff t ↔ b+1 ≤ t ∧ t ≤ m*(a+b) := by
  rw [wronskian_coeff]
  exact signedCoeff_pos_iff hm hab t

theorem wronskian_zero_outside (hab : b ≤ a) (t : ℕ)
    (ht : t ≤ b ∨ m*(a+b) < t) :
    (wronskian (rectangle m a) (rectangle m b)).coeff t = 0 := by
  rw [wronskian_coeff]
  exact ht.elim (signedCoeff_zero_of_small hab t) (signedCoeff_zero_of_large t)

theorem wronskian_swap (P Q : Polynomial ℤ) : wronskian Q P = -wronskian P Q := by
  unfold wronskian
  ring

theorem wronskian_diag (P : Polynomial ℤ) : wronskian P P = 0 := by
  unfold wronskian
  ring

#print axioms wronskian_pos_iff
#print axioms wronskian_zero_outside
#print axioms wronskian_swap
end KiwiLean.Wave44_1
