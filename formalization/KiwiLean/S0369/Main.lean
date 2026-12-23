import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic

/-!
# S0369: distinct-summands Balog–Szemerédi counterexample — counting core

Tao's §4.9 question in Croot–Lev asks whether a dense bipartite graph `G ⊆ A × B` with
`|A +_G B| < K |A|` must contain rectangles of constant relative size whose full sumset has
size at most a constant times `|A|`.  The ranked counterexample works in the digit box
`A₀ = {0,…,q-1}^n`, with second summand the standard basis, and the graph keeping the pairs whose
digit is at most `q - 2`.

This file formalizes the counting layer of that construction:

* `card_box`, `card_fiber`: the box and its coordinate fibres have `q^n` and `q^(n-1)` points.
* `addE`, `addE_inj_core`: the map `(a, i) ↦ a + e_i` is injective on the pairs whose `i`-th digit
  is maximal, i.e. precisely on the pairs the graph drops.  This is what makes the dropped pairs
  useful: their sums leave the box and hence determine the pair.
* `card_maxPairs`: the dropped pairs are counted coordinate by coordinate.
-/


namespace KiwiLean.S0369
open Finset

def addE {n q : ℕ} (a : Fin n → Fin q) (i : Fin n) : Fin n → ℕ :=
  Function.update (fun j => (a j).val) i ((a i).val + 1)

@[simp] theorem addE_self {n q : ℕ} (a : Fin n → Fin q) (i : Fin n) :
    addE a i i = (a i).val + 1 := by
  simp [addE]

theorem addE_of_ne {n q : ℕ} {a : Fin n → Fin q} {i j : Fin n} (h : j ≠ i) :
    addE a i j = (a j).val := by
  simp [addE, Function.update_of_ne h]

theorem card_box (n q : ℕ) : (Finset.univ : Finset (Fin n → Fin q)).card = q ^ n := by
  rw [Finset.card_univ, Fintype.card_fun]
  simp

theorem card_fiber (m q : ℕ) (i : Fin (m + 1)) (c : Fin q) :
    (Finset.univ.filter (fun a : Fin (m + 1) → Fin q => a i = c)).card = q ^ m := by
  have hinj : Function.Injective
      (fun p : Fin m → Fin q => Fin.insertNth (α := fun _ => Fin q) i c p) :=
    Fin.insertNth_right_injective (α := fun _ => Fin q) (p := i) c
  have hset : (Finset.univ.filter (fun a : Fin (m + 1) → Fin q => a i = c))
      = Finset.univ.image (fun p : Fin m → Fin q =>
          Fin.insertNth (α := fun _ => Fin q) i c p) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro ha
      exact ⟨i.removeNth a, by rw [Fin.insertNth_eq_iff]; exact ⟨ha.symm, rfl⟩⟩
    · rintro ⟨p, rfl⟩
      simp
  rw [hset, Finset.card_image_of_injective _ hinj, card_box]

theorem addE_inj_core {n q : ℕ} (hq : 2 ≤ q) (a a' : Fin n → Fin q) (i i' : Fin n)
    (ha : (a i).val = q - 1) (ha' : (a' i').val = q - 1)
    (h : addE a i = addE a' i') : i = i' ∧ a = a' := by
  have hii : i = i' := by
    have h1 := congrFun h i
    rw [addE_self] at h1
    by_contra hne
    rw [addE_of_ne (j := i) (i := i') (a := a') hne] at h1
    have := (a' i).isLt
    omega
  refine ⟨hii, ?_⟩
  rw [hii] at h ha
  funext j
  by_cases hj : j = i'
  · have h1 := congrFun h i'
    rw [addE_self, addE_self] at h1
    rw [hj]
    exact Fin.ext (by omega)
  · have h1 := congrFun h j
    rw [addE_of_ne (j := j) (i := i') hj, addE_of_ne (j := j) (i := i') hj] at h1
    exact Fin.ext h1

def graphSum {n q : ℕ} (A : Finset (Fin n → Fin q)) (I : Finset (Fin n)) : Finset (Fin n → ℕ) :=
  ((A.product I).filter (fun p => (p.1 p.2).val ≤ q - 2)).image (fun p => addE p.1 p.2)

def fullSum {n q : ℕ} (A : Finset (Fin n → Fin q)) (I : Finset (Fin n)) : Finset (Fin n → ℕ) :=
  (A.product I).image (fun p => addE p.1 p.2)

def maxPairs {n q : ℕ} (A : Finset (Fin n → Fin q)) (I : Finset (Fin n)) :
    Finset ((Fin n → Fin q) × Fin n) :=
  (A.product I).filter (fun p => (p.1 p.2).val = q - 1)

theorem card_maxPairs {n q : ℕ} (A : Finset (Fin n → Fin q)) (I : Finset (Fin n)) :
    (maxPairs A I).card = ∑ i ∈ I, (A.filter (fun a => (a i).val = q - 1)).card := by
  rw [maxPairs, Finset.card_filter, Finset.product_eq_sprod, Finset.sum_product,
    Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.card_filter]

/-- The number of maximal digits of a box point. -/
def X {n q : ℕ} (a : Fin n → Fin q) : ℕ :=
  (Finset.univ.filter (fun i => (a i).val = q - 1)).card

theorem removeNth_fiber_inj {m q : ℕ} (i : Fin (m + 1)) (c : Fin q) :
    ∀ a ∈ Finset.univ.filter (fun a : Fin (m + 1) → Fin q => a i = c),
      ∀ a' ∈ Finset.univ.filter (fun a : Fin (m + 1) → Fin q => a i = c),
      i.removeNth a = i.removeNth a' → a = a' := by
  intro a ha a' ha' h
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ha'
  rw [← Fin.insertNth_self_removeNth i a, ← Fin.insertNth_self_removeNth i a', ha, ha', h]

theorem removeNth_fiber_image {m q : ℕ} (i : Fin (m + 1)) (c : Fin q) :
    (Finset.univ.filter (fun a : Fin (m + 1) → Fin q => a i = c)).image (Fin.removeNth i)
      = Finset.univ := by
  refine Finset.eq_univ_of_forall (fun f => ?_)
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨Fin.insertNth (α := fun _ => Fin q) i c f, by simp, by simp⟩

/-- A two-coordinate fibre of the box has `q ^ (m - 1)` points. -/
theorem card_fiber2 {m q : ℕ} (hm : 1 ≤ m) (i j : Fin (m + 1)) (hij : j ≠ i) (c c' : Fin q) :
    (Finset.univ.filter (fun a : Fin (m + 1) → Fin q => a i = c ∧ a j = c')).card = q ^ (m - 1) := by
  obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hij
  have hmap : (Finset.univ.filter (fun a : Fin (m + 1) → Fin q => a i = c ∧ a j = c')).image
        (Fin.removeNth i)
      = Finset.univ.filter (fun f : Fin m → Fin q => f k = c') := by
    ext f
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, ⟨ha1, ha2⟩, rfl⟩
      show a (i.succAbove k) = c'
      rw [hk]
      exact ha2
    · intro hf
      refine ⟨Fin.insertNth (α := fun _ => Fin q) i c f, ⟨by simp, ?_⟩, by simp⟩
      rw [← hk]
      simpa using hf
  have hinj : ∀ a ∈ Finset.univ.filter (fun a : Fin (m + 1) → Fin q => a i = c ∧ a j = c'),
      ∀ a' ∈ Finset.univ.filter (fun a : Fin (m + 1) → Fin q => a i = c ∧ a j = c'),
      i.removeNth a = i.removeNth a' → a = a' := by
    intro a ha a' ha' h
    exact removeNth_fiber_inj i c a (by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      exact ha.1) a' (by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha' ⊢
      exact ha'.1) h
  rw [← Finset.card_image_of_injOn hinj, hmap]
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [card_fiber, Nat.add_sub_cancel]


theorem card_max_fiber {m q : ℕ} (hq : 2 ≤ q) (i : Fin (m + 1)) :
    (Finset.univ.filter (fun a : Fin (m + 1) → Fin q => (a i).val = q - 1)).card = q ^ m := by
  have hcongr : (Finset.univ.filter (fun a : Fin (m + 1) → Fin q => (a i).val = q - 1))
      = Finset.univ.filter (fun a : Fin (m + 1) → Fin q => a i = ⟨q - 1, by omega⟩) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h; exact Fin.ext h
    · intro h; rw [h]
  rw [hcongr, card_fiber]

theorem card_max_fiber2 {m q : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m) (i j : Fin (m + 1)) (hij : j ≠ i) :
    (Finset.univ.filter (fun a : Fin (m + 1) → Fin q =>
      (a i).val = q - 1 ∧ (a j).val = q - 1)).card = q ^ (m - 1) := by
  have hcongr : (Finset.univ.filter (fun a : Fin (m + 1) → Fin q =>
        (a i).val = q - 1 ∧ (a j).val = q - 1))
      = Finset.univ.filter (fun a : Fin (m + 1) → Fin q =>
        a i = ⟨q - 1, by omega⟩ ∧ a j = ⟨q - 1, by omega⟩) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨Fin.ext h1, Fin.ext h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨by rw [h1], by rw [h2]⟩
  rw [hcongr, card_fiber2 hm i j hij]

/-- First moment of the number of maximal digits over the digit box. -/
theorem sum_X (m q : ℕ) (hq : 2 ≤ q) :
    ∑ a : Fin (m + 1) → Fin q, X a = (m + 1) * q ^ m := by
  have h : ∀ a : Fin (m + 1) → Fin q, X a
      = ∑ i : Fin (m + 1), (if (a i).val = q - 1 then (1 : ℕ) else 0) := by
    intro a
    rw [X, Finset.card_filter]
  rw [Finset.sum_congr rfl (fun a _ => h a), Finset.sum_comm]
  have h2 : ∀ i : Fin (m + 1),
      (∑ a : Fin (m + 1) → Fin q, (if (a i).val = q - 1 then (1 : ℕ) else 0)) = q ^ m := by
    intro i
    rw [← Finset.card_filter]
    exact card_max_fiber hq i
  rw [Finset.sum_congr rfl (fun i _ => h2 i), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]

/-- Second moment of the number of maximal digits over the digit box. -/
theorem sum_X_sq (m q : ℕ) (hq : 2 ≤ q) (hm : 1 ≤ m) :
    ∑ a : Fin (m + 1) → Fin q, X a * X a
      = (m + 1) * q ^ m + (m + 1) * m * q ^ (m - 1) := by
  classical
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hf : ∀ a : Fin (m' + 1 + 1) → Fin q, X a
      = ∑ i : Fin (m' + 1 + 1), (if (a i).val = q - 1 then (1 : ℕ) else 0) := by
    intro a
    rw [X, Finset.card_filter]
  have hinner : ∀ i j : Fin (m' + 1 + 1),
      (∑ a : Fin (m' + 1 + 1) → Fin q,
        (if ((a i).val = q - 1 ∧ (a j).val = q - 1) then (1 : ℕ) else 0))
        = if i = j then q ^ (m' + 1) else q ^ m' := by
    intro i j
    by_cases hij : i = j
    · rw [ite_eq_left hij, ← Finset.card_filter]
      have hset : (Finset.univ.filter (fun a : Fin (m' + 1 + 1) → Fin q =>
            ((a i).val = q - 1 ∧ (a j).val = q - 1)))
          = Finset.univ.filter (fun a : Fin (m' + 1 + 1) → Fin q => (a i).val = q - 1) := by
        ext a
        rw [Finset.mem_filter, Finset.mem_filter, hij]
        tauto
      rw [hset, card_max_fiber hq i]
    · rw [ite_eq_right hij, ← Finset.card_filter]
      exact card_max_fiber2 hq (by omega) i j (Ne.symm hij)
  have h : ∀ a : Fin (m' + 1 + 1) → Fin q, X a * X a
      = ∑ i, ∑ j, (if ((a i).val = q - 1 ∧ (a j).val = q - 1) then (1 : ℕ) else 0) := by
    intro a
    rw [hf a, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    by_cases h1 : (a i).val = q - 1 <;> by_cases h2 : (a j).val = q - 1 <;> simp [h1, h2]
  have h3 : ∀ (g : (Fin (m' + 1 + 1) → Fin q) → Fin (m' + 1 + 1) → Fin (m' + 1 + 1) → ℕ),
      (∑ a, ∑ i, ∑ j, g a i j) = ∑ i, ∑ j, ∑ a, g a i j := by
    intro g
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun a _ => h a)]
  rw [h3 (fun a i j => if ((a i).val = q - 1 ∧ (a j).val = q - 1) then (1 : ℕ) else 0)]
  rw [Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => hinner i j))]
  have hrow : ∀ i : Fin (m' + 1 + 1),
      (∑ j : Fin (m' + 1 + 1), (if i = j then q ^ (m' + 1) else q ^ m'))
        = q ^ (m' + 1) + (m' + 1) * q ^ m' := by
    intro i
    have hp : q ^ m' ≤ q ^ (m' + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hstep : ∀ j : Fin (m' + 1 + 1),
        (if i = j then q ^ (m' + 1) else q ^ m')
          = q ^ m' + (if i = j then (q ^ (m' + 1) - q ^ m') else 0) := by
      intro j
      by_cases h : i = j
      · rw [ite_eq_left h, ite_eq_left h]
        exact (Nat.add_sub_cancel' hp).symm
      · simp [h]
    rw [Finset.sum_congr rfl (fun j _ => hstep j), Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ i)]
    simp only [smul_eq_mul]
    have hqpow : q ^ (m' + 1) = q * q ^ m' := by rw [pow_succ, Nat.mul_comm]
    have hexp : (m' + 1 + 1) * q ^ m' + (q * q ^ m' - q ^ m') = q * q ^ m' + (m' + 1) * q ^ m' := by
      have h1 : q * q ^ m' - q ^ m' = (q - 1) * q ^ m' := by
        rw [Nat.sub_mul, Nat.one_mul]
      rw [h1, ← Nat.add_mul]
      have h2 : (m' + 1 + 1) + (q - 1) = q + (m' + 1) := by omega
      rw [h2, Nat.add_mul]
    rw [hqpow, hexp]
  rw [Finset.sum_congr rfl (fun i _ => hrow i), Finset.sum_add_distrib, Finset.sum_const,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, smul_eq_mul]
  have : ((m' + 1 + 1) * q ^ (m' + 1) + (m' + 1 + 1) * ((m' + 1) * q ^ m'))
      = (m' + 1 + 1) * q ^ (m' + 1) + (m' + 1 + 1) * (m' + 1) * q ^ m' := by
    ring
  rw [this]


/-- The number of maximal digits of a box point over a set `I` of coordinates. -/
def XI {n q : ℕ} (I : Finset (Fin n)) (a : Fin n → Fin q) : ℕ :=
  (I.filter (fun i => (a i).val = q - 1)).card

/-- First moment of `XI` over the digit box. -/
theorem sum_XI (m q : ℕ) (hq : 2 ≤ q) (I : Finset (Fin (m + 1))) :
    ∑ a : Fin (m + 1) → Fin q, XI I a = I.card * q ^ m := by
  have h : ∀ a : Fin (m + 1) → Fin q, XI I a
      = ∑ i ∈ I, (if (a i).val = q - 1 then (1 : ℕ) else 0) := by
    intro a
    rw [XI, Finset.card_filter]
  rw [Finset.sum_congr rfl (fun a _ => h a), Finset.sum_comm]
  have h2 : ∀ i ∈ I,
      (∑ a : Fin (m + 1) → Fin q, (if (a i).val = q - 1 then (1 : ℕ) else 0)) = q ^ m := by
    intro i _
    rw [← Finset.card_filter]
    exact card_max_fiber hq i
  rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul]

/-- Second moment of `XI` over the digit box. -/
theorem sum_XI_sq (m q : ℕ) (hq : 2 ≤ q) (hm : 1 ≤ m) (I : Finset (Fin (m + 1))) :
    ∑ a : Fin (m + 1) → Fin q, XI I a * XI I a
      = I.card * q ^ m + I.card * (I.card - 1) * q ^ (m - 1) := by
  classical
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hf : ∀ a : Fin (m' + 1 + 1) → Fin q, XI I a
      = ∑ i ∈ I, (if (a i).val = q - 1 then (1 : ℕ) else 0) := by
    intro a
    rw [XI, Finset.card_filter]
  have hinner : ∀ i ∈ I, ∀ j ∈ I,
      (∑ a : Fin (m' + 1 + 1) → Fin q,
        (if ((a i).val = q - 1 ∧ (a j).val = q - 1) then (1 : ℕ) else 0))
        = if i = j then q ^ (m' + 1) else q ^ m' := by
    intro i _ j _
    by_cases hij : i = j
    · rw [ite_eq_left hij, ← Finset.card_filter]
      have hset : (Finset.univ.filter (fun a : Fin (m' + 1 + 1) → Fin q =>
            ((a i).val = q - 1 ∧ (a j).val = q - 1)))
          = Finset.univ.filter (fun a : Fin (m' + 1 + 1) → Fin q => (a i).val = q - 1) := by
        ext a
        rw [Finset.mem_filter, Finset.mem_filter, hij]
        tauto
      rw [hset, card_max_fiber hq i]
    · rw [ite_eq_right hij, ← Finset.card_filter]
      exact card_max_fiber2 hq (by omega) i j (Ne.symm hij)
  have h : ∀ a : Fin (m' + 1 + 1) → Fin q, XI I a * XI I a
      = ∑ i ∈ I, ∑ j ∈ I,
          (if ((a i).val = q - 1 ∧ (a j).val = q - 1) then (1 : ℕ) else 0) := by
    intro a
    rw [hf a, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    by_cases h1 : (a i).val = q - 1 <;> by_cases h2 : (a j).val = q - 1 <;> simp [h1, h2]
  have h3 : ∀ (g : (Fin (m' + 1 + 1) → Fin q) → Fin (m' + 1 + 1) → Fin (m' + 1 + 1) → ℕ),
      (∑ a, ∑ i ∈ I, ∑ j ∈ I, g a i j) = ∑ i ∈ I, ∑ j ∈ I, ∑ a, g a i j := by
    intro g
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun a _ => h a)]
  rw [h3 (fun a i j => if ((a i).val = q - 1 ∧ (a j).val = q - 1) then (1 : ℕ) else 0)]
  rw [Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (fun j hj => hinner i hi j hj))]
  have hrow : ∀ i ∈ I,
      (∑ j ∈ I, (if i = j then q ^ (m' + 1) else q ^ m'))
        = q ^ (m' + 1) + (I.card - 1) * q ^ m' := by
    intro i hi
    have hp : q ^ m' ≤ q ^ (m' + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hstep : ∀ j ∈ I,
        (if i = j then q ^ (m' + 1) else q ^ m')
          = q ^ m' + (if i = j then (q ^ (m' + 1) - q ^ m') else 0) := by
      intro j _
      by_cases h : i = j
      · rw [ite_eq_left h, ite_eq_left h]
        exact (Nat.add_sub_cancel' hp).symm
      · simp [h]
    have hqpow : q ^ (m' + 1) = q * q ^ m' := by rw [pow_succ, Nat.mul_comm]
    have hpos : 1 ≤ I.card := Finset.card_pos.mpr ⟨i, hi⟩
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
      Finset.sum_ite_eq, ite_eq_left hi, hqpow]
    have h1 : q * q ^ m' - q ^ m' = (q - 1) * q ^ m' := by rw [Nat.sub_mul, Nat.one_mul]
    rw [h1, ← Nat.add_mul, ← Nat.add_mul]
    congr 1
    omega
  rw [Finset.sum_congr rfl hrow, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
    smul_eq_mul, smul_eq_mul]
  have harith : I.card * q ^ (m' + 1) + I.card * ((I.card - 1) * q ^ m')
      = I.card * q ^ (m' + 1) + I.card * (I.card - 1) * q ^ m' := by
    ring
  rw [harith]


/-- First moment of `XI` over the box, as a real number. -/
theorem sum_XI_cast (m q : ℕ) (hq : 2 ≤ q) (I : Finset (Fin (m + 1))) :
    ∑ a : Fin (m + 1) → Fin q, (XI I a : ℝ) = (I.card : ℝ) * (q : ℝ) ^ m := by
  rw [← Nat.cast_sum, sum_XI m q hq I]
  push_cast
  ring

/-- Second moment of `XI` over the box, as a real number. -/
theorem sum_XI_sq_cast (m q : ℕ) (hq : 2 ≤ q) (hm : 1 ≤ m) (I : Finset (Fin (m + 1))) :
    ∑ a : Fin (m + 1) → Fin q, (XI I a : ℝ) ^ 2
      = (I.card : ℝ) * (q : ℝ) ^ m + (I.card : ℝ) * ((I.card : ℝ) - 1) * (q : ℝ) ^ (m - 1) := by
  have hsq : ∀ a : Fin (m + 1) → Fin q, ((XI I a : ℝ)) ^ 2 = ((XI I a * XI I a : ℕ) : ℝ) := by
    intro a
    push_cast
    ring
  rw [Finset.sum_congr rfl (fun a _ => hsq a), ← Nat.cast_sum, sum_XI_sq m q hq hm I]
  rcases Nat.eq_zero_or_pos I.card with h0 | h0
  · have hI : I = ∅ := Finset.card_eq_zero.mp h0
    simp [hI]
  · push_cast [Nat.cast_sub h0]
    ring

/-- The centred second moment of `XI` is at most `|I| q ^ (m+1)`, i.e. `(m+2)`-dimensional box. -/
theorem variance_bound (m q : ℕ) (hq : 2 ≤ q) (I : Finset (Fin (m + 1 + 1))) :
    ∑ a : Fin (m + 1 + 1) → Fin q, ((XI I a : ℝ) - (I.card : ℝ) / (q : ℝ)) ^ 2
      ≤ ((I.card : ℝ) / (q : ℝ)) * (q : ℝ) ^ (m + 1 + 1) := by
  have hq0 : (0 : ℝ) < (q : ℝ) := by
    have : (0 : ℕ) < q := by omega
    exact_mod_cast this
  set Q : ℝ := (q : ℝ) ^ m with hQ
  set Ic : ℝ := (I.card : ℝ) with hIc
  have h1 : (q : ℝ) ^ (m + 1) = (q : ℝ) * Q := by
    rw [hQ, pow_succ']
  have h2 : (q : ℝ) ^ (m + 1 + 1) = (q : ℝ) * ((q : ℝ) * Q) := by
    rw [pow_succ', h1]
  have hX : (∑ a : Fin (m + 1 + 1) → Fin q, (XI I a : ℝ)) = Ic * ((q : ℝ) * Q) := by
    rw [sum_XI_cast (m + 1) q hq I, h1]
  have hX2 : (∑ a : Fin (m + 1 + 1) → Fin q, (XI I a : ℝ) ^ 2)
      = Ic * ((q : ℝ) * Q) + Ic * (Ic - 1) * Q := by
    rw [sum_XI_sq_cast (m + 1) q hq (by omega) I, h1, hQ, Nat.add_sub_cancel]
  have hterm : ∀ a : Fin (m + 1 + 1) → Fin q,
      ((XI I a : ℝ) - Ic / (q : ℝ)) ^ 2
        = (XI I a : ℝ) ^ 2 - 2 * (Ic / (q : ℝ)) * (XI I a : ℝ) + (Ic / (q : ℝ)) ^ 2 := by
    intro a
    ring
  have hconst : (∑ _a : Fin (m + 1 + 1) → Fin q, (Ic / (q : ℝ)) ^ 2)
      = (q : ℝ) ^ (m + 1 + 1) * (Ic / (q : ℝ)) ^ 2 := by
    rw [Finset.sum_const, card_box, nsmul_eq_mul]
    push_cast
    ring
  have hmul : (∑ a : Fin (m + 1 + 1) → Fin q, 2 * (Ic / (q : ℝ)) * (XI I a : ℝ))
      = 2 * (Ic / (q : ℝ)) * (Ic * ((q : ℝ) * Q)) := by
    rw [← Finset.mul_sum, hX]
  rw [Finset.sum_congr rfl (fun a _ => hterm a), Finset.sum_add_distrib, Finset.sum_sub_distrib,
    hconst, hmul, hX2, h2]
  have hqne : (q : ℝ) ≠ 0 := ne_of_gt hq0
  rw [div_mul_eq_mul_div, div_pow]
  field_simp
  ring_nf
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) I.card) (le_of_lt (pow_pos hq0 m)),
    Nat.cast_nonneg (α := ℝ) I.card, pow_pos hq0 m, hq0]


/-- Adding a fixed basis vector is injective. -/
theorem addE_injective {n q : ℕ} (i : Fin n) :
    Function.Injective (fun a : Fin n → Fin q => addE a i) := by
  intro a a' h
  have h' : addE a i = addE a' i := h
  clear h
  funext j
  by_cases hj : j = i
  · have h1 := congrFun h' i
    rw [addE_self, addE_self] at h1
    rw [hj]
    exact Fin.ext (by omega)
  · have h1 := congrFun h' j
    rw [addE_of_ne (j := j) (i := i) hj, addE_of_ne (j := j) (i := i) hj] at h1
    exact Fin.ext h1

/-- The full sumset is at least as large as the first factor. -/
theorem card_le_fullSum {n q : ℕ} (A : Finset (Fin n → Fin q)) (I : Finset (Fin n))
    (hI : I.Nonempty) : A.card ≤ (fullSum A I).card := by
  obtain ⟨i, hi⟩ := hI
  have hinj := addE_injective (q := q) i
  have hsub : A.image (fun a => addE a i) ⊆ fullSum A I := by
    intro x hx
    simp only [Finset.mem_image] at hx
    obtain ⟨a, ha, rfl⟩ := hx
    simp only [fullSum, Finset.mem_image]
    exact ⟨(a, i), by simp [ha, hi], rfl⟩
  calc A.card = (A.image (fun a => addE a i)).card := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ (fullSum A I).card := Finset.card_le_card hsub

/-- The sum of the maximal-digit counts over `A` is bounded by the full sumset size. -/
theorem sum_XI_le_fullSum (n q : ℕ) (hq : 2 ≤ q) (A : Finset (Fin n → Fin q)) (I : Finset (Fin n)) :
    (∑ a ∈ A, XI I a) ≤ (fullSum A I).card := by
  have hkey : (maxPairs A I).card = ∑ a ∈ A, XI I a := by
    rw [card_maxPairs]
    have hfil : ∀ i : Fin n, (A.filter (fun a => (a i).val = q - 1)).card
        = ∑ a ∈ A, (if (a i).val = q - 1 then (1 : ℕ) else 0) := fun i => by
      rw [Finset.card_filter]
    rw [Finset.sum_congr rfl (fun i _ => hfil i), Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [XI, Finset.card_filter]
  have hinj : ∀ p ∈ maxPairs A I, ∀ p' ∈ maxPairs A I,
      addE p.1 p.2 = addE p'.1 p'.2 → p = p' := by
    intro p hp p' hp' heq
    simp only [maxPairs, Finset.mem_filter] at hp hp'
    obtain ⟨h2, h1⟩ := addE_inj_core hq p.1 p'.1 p.2 p'.2 hp.2 hp'.2 heq
    exact Prod.ext h1 h2
  have hsub : (maxPairs A I).image (fun p => addE p.1 p.2) ⊆ fullSum A I :=
    Finset.image_subset_image (Finset.filter_subset _ _)
  calc (∑ a ∈ A, XI I a) = (maxPairs A I).card := hkey.symm
    _ = ((maxPairs A I).image (fun p => addE p.1 p.2)).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (fullSum A I).card := Finset.card_le_card hsub

end KiwiLean.S0369

#print axioms KiwiLean.S0369.addE_injective
#print axioms KiwiLean.S0369.card_le_fullSum
#print axioms KiwiLean.S0369.sum_XI_le_fullSum
