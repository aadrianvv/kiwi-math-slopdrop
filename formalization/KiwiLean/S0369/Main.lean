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


/-- Chebyshev step: the rows with fewer than `|I| / (2q)` maximal digits are few. -/
theorem bad_card_bound {m q : ℕ} (hq : 2 ≤ q) (A : Finset (Fin (m + 1 + 1) → Fin q))
    (I : Finset (Fin (m + 1 + 1))) (hI : 0 < I.card) :
    ((A.filter (fun a => 2 * q * XI I a < I.card)).card : ℝ) * (I.card : ℝ)
      ≤ 4 * (q : ℝ) ^ (m + 1 + 1) * (q : ℝ) := by
  have hq0 : (0 : ℝ) < (q : ℝ) := by
    have hq' : (0 : ℕ) < q := by omega
    exact_mod_cast hq'
  have hIc : (0 : ℝ) < (I.card : ℝ) := by exact_mod_cast hI
  set Ic : ℝ := (I.card : ℝ) with hIcdef
  set μ : ℝ := Ic / (q : ℝ) with hμdef
  have hμ : 0 < μ := div_pos hIc hq0
  set bad : Finset (Fin (m + 1 + 1) → Fin q)
    := A.filter (fun a => 2 * q * XI I a < I.card) with hbad
  have h1 : ∀ a ∈ bad, (μ / 2) ^ 2 ≤ ((XI I a : ℝ) - μ) ^ 2 := by
    intro a ha
    simp only [hbad, Finset.mem_filter] at ha
    have hlt : 2 * (q : ℝ) * (XI I a : ℝ) < Ic := by
      have hcast : ((2 * q * XI I a : ℕ) : ℝ) < (I.card : ℝ) := by exact_mod_cast ha.2
      push_cast at hcast
      linarith
    have hx : (XI I a : ℝ) < μ / 2 := by
      have h2 : (XI I a : ℝ) * (2 * (q : ℝ)) < Ic := by nlinarith [hlt]
      have h3 : (0 : ℝ) < 2 * (q : ℝ) := by positivity
      have h4 := (lt_div_iff₀ h3).mpr h2
      have heq : Ic / (2 * (q : ℝ)) = μ / 2 := by
        rw [hμdef, div_div, mul_comm]
      rwa [heq] at h4
    have hsq : ((XI I a : ℝ) - μ) ^ 2 = (μ - (XI I a : ℝ)) ^ 2 := by ring
    rw [hsq]
    have hf1 : 0 ≤ μ / 2 - (XI I a : ℝ) := by linarith
    have hf2 : 0 ≤ 3 * μ / 2 - (XI I a : ℝ) := by linarith
    nlinarith [mul_nonneg hf1 hf2]
  have h2 : ((bad.card : ℕ) : ℝ) * (μ / 2) ^ 2
      ≤ ∑ a ∈ bad, ((XI I a : ℝ) - μ) ^ 2 := by
    have h := Finset.sum_le_sum h1
    simpa only [Finset.sum_const, nsmul_eq_mul] using h
  have h3 : (∑ a ∈ bad, ((XI I a : ℝ) - μ) ^ 2)
      ≤ ∑ a : Fin (m + 1 + 1) → Fin q, ((XI I a : ℝ) - μ) ^ 2 := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ => sq_nonneg _)
    rw [hbad]
    exact Finset.subset_univ _
  have h4 : (∑ a : Fin (m + 1 + 1) → Fin q, ((XI I a : ℝ) - μ) ^ 2)
      ≤ μ * (q : ℝ) ^ (m + 1 + 1) := by
    simpa [hμdef] using variance_bound m q hq I
  have hmain : ((bad.card : ℕ) : ℝ) * (μ / 2) ^ 2 ≤ μ * (q : ℝ) ^ (m + 1 + 1) :=
    le_trans h2 (le_trans h3 h4)
  have hstep : ((bad.card : ℕ) : ℝ) * μ ≤ 4 * (q : ℝ) ^ (m + 1 + 1) := by
    nlinarith [hmain, hμ, Nat.cast_nonneg (α := ℝ) bad.card]
  have hfinal := mul_le_mul_of_nonneg_right hstep (le_of_lt hq0)
  rw [mul_assoc, hμdef, div_mul_cancel₀ Ic (ne_of_gt hq0)] at hfinal
  exact hfinal


/-- The rows with many maximal digits alone already force a large full sumset. -/
theorem good_lower {m q : ℕ} (hq : 2 ≤ q) (A : Finset (Fin (m + 1 + 1) → Fin q))
    (I : Finset (Fin (m + 1 + 1))) :
    ((A.card : ℝ) - ((A.filter (fun a => 2 * q * XI I a < I.card)).card : ℝ))
        * ((I.card : ℝ) / (q : ℝ) / 2)
      ≤ ((fullSum A I).card : ℝ) := by
  classical
  have hq0 : (0 : ℝ) < (q : ℝ) := by
    have hq' : (0 : ℕ) < q := by omega
    exact_mod_cast hq'
  set bad : Finset (Fin (m + 1 + 1) → Fin q)
    := A.filter (fun a => 2 * q * XI I a < I.card) with hbad
  set μ : ℝ := (I.card : ℝ) / (q : ℝ) with hμdef
  have hlow : ((A \ bad).card : ℝ) * (μ / 2) ≤ ∑ a ∈ A \ bad, (XI I a : ℝ) := by
    have h1 : ∀ a ∈ A \ bad, μ / 2 ≤ (XI I a : ℝ) := by
      intro a ha
      obtain ⟨haA, hnot⟩ := Finset.mem_sdiff.mp ha
      have hp : ¬ (2 * q * XI I a < I.card) := fun hlt =>
        hnot (Finset.mem_filter.mpr ⟨haA, hlt⟩)
      have hge : (I.card : ℝ) ≤ 2 * (q : ℝ) * (XI I a : ℝ) := by
        have hnat : I.card ≤ 2 * q * XI I a := by omega
        have hcast : ((I.card : ℕ) : ℝ) ≤ ((2 * q * XI I a : ℕ) : ℝ) := by exact_mod_cast hnat
        push_cast at hcast
        linarith
      rw [hμdef, div_div, div_le_iff₀ (by positivity)]
      nlinarith [hge]
    have hsum := Finset.sum_le_sum h1
    simpa only [Finset.sum_const, nsmul_eq_mul] using hsum
  have hmono : (∑ a ∈ A \ bad, (XI I a : ℝ)) ≤ ∑ a ∈ A, (XI I a : ℝ) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun x _ _ => ?_)
    exact Nat.cast_nonneg (XI I x)
  have hcast : (∑ a ∈ A, (XI I a : ℝ)) ≤ ((fullSum A I).card : ℝ) := by
    have h := sum_XI_le_fullSum (m + 1 + 1) q hq A I
    exact_mod_cast h
  have hsub : bad ⊆ A := by rw [hbad]; exact Finset.filter_subset _ A
  have hcard : ((A \ bad).card : ℝ) = (A.card : ℝ) - (bad.card : ℝ) := by
    have hle : bad.card ≤ A.card := Finset.card_le_card hsub
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Nat.cast_sub hle]
  rw [← hcard]
  exact le_trans hlow (le_trans hmono hcast)

/-- **A strengthened digit-box lower bound.** For a digit box of side `q` in dimension `m + 2`, a set
`A` of rows of relative size at least `c` and a coordinate set `I` of relative size at least `c`,
the full sumset of `A` with the basis vectors indexed by `I` has size at least
`(c^3/16) (1 + n/q) q^n` with `n = m + 2`. -/
theorem lower_bound_strong {m q : ℕ} (hq : 2 ≤ q) {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (A : Finset (Fin (m + 1 + 1) → Fin q)) (I : Finset (Fin (m + 1 + 1)))
    (hA : c * (q : ℝ) ^ (m + 1 + 1) ≤ (A.card : ℝ))
    (hI : c * ((m + 1 + 1 : ℕ) : ℝ) ≤ (I.card : ℝ)) :
    (c ^ 3 / 16) * (1 + ((m + 1 + 1 : ℕ) : ℝ) / (q : ℝ)) * (q : ℝ) ^ (m + 1 + 1)
      ≤ ((fullSum A I).card : ℝ) := by
  classical
  have hq0 : (0 : ℝ) < (q : ℝ) := by
    have hq' : (0 : ℕ) < q := by omega
    exact_mod_cast hq'
  set N : ℝ := ((m + 1 + 1 : ℕ) : ℝ) with hN
  have hN1 : (1 : ℝ) ≤ N := by
    rw [hN]
    have h : (1 : ℕ) ≤ m + 1 + 1 := by omega
    exact_mod_cast h
  set QN : ℝ := (q : ℝ) ^ (m + 1 + 1) with hQN
  have hQNpos : 0 < QN := by rw [hQN]; positivity
  set Ic : ℝ := (I.card : ℝ) with hIc
  set Ac : ℝ := (A.card : ℝ) with hAc
  set μ : ℝ := Ic / (q : ℝ) with hμ
  have hIcN : Ic ≤ N := by
    rw [hIc, hN]
    have h : I.card ≤ m + 1 + 1 := by simpa using Finset.card_le_univ I
    exact_mod_cast h
  have hAcQ : Ac ≤ QN := by
    rw [hAc, hQN]
    have h : A.card ≤ q ^ (m + 1 + 1) := by simpa using Finset.card_le_univ A
    exact_mod_cast h
  have hIcpos : 0 < Ic := by
    have h2 : (0 : ℝ) < Ic := by
      rw [hIc]
      have : (0 : ℝ) < (0 : ℝ) + c * N := by nlinarith [hc0, hN1]
      linarith
    exact h2
  have hIpos : 0 < I.card := by
    have h2 : (0 : ℝ) < (I.card : ℝ) := by rw [← hIc]; exact hIcpos
    exact_mod_cast h2
  have hμpos : 0 < μ := by rw [hμ]; exact div_pos hIcpos hq0
  have hlow := good_lower (m := m) (q := q) hq A I
  have hbad := bad_card_bound (m := m) (q := q) hq A I hIpos
  have hcast : Ac ≤ ((fullSum A I).card : ℝ) := by
    rw [hAc]
    have h := card_le_fullSum A I (Finset.card_pos.mp hIpos)
    exact_mod_cast h
  have hAc' : c * QN ≤ Ac := by rw [hQN, hAc]; exact hA
  have hμc : c * N / (q : ℝ) ≤ μ := by
    rw [hμ, div_le_iff₀ hq0]
    rw [div_mul_cancel₀ _ (ne_of_gt hq0)]
    exact hI
  by_cases hcase : 8 ≤ c * μ
  · have hIc8 : 8 * (q : ℝ) ≤ c * Ic := by
      have h1 : 8 * (q : ℝ) ≤ c * Ic / (q : ℝ) * (q : ℝ) := by
        have h2 : c * Ic / (q : ℝ) = c * μ := by rw [hμ]; ring
        rw [h2]
        exact mul_le_mul_of_nonneg_right hcase (le_of_lt hq0)
      rwa [div_mul_cancel₀ _ (ne_of_gt hq0)] at h1
    have hqle : (q : ℝ) ≤ N := by nlinarith [hIc8, hIcN, hc1, hq0, hIcpos]
    have hbadle : ((A.filter (fun a => 2 * q * XI I a < I.card)).card : ℝ) ≤ c * QN / 2 := by
      have h1 : ((A.filter (fun a => 2 * q * XI I a < I.card)).card : ℝ) * Ic
          ≤ 4 * QN * (q : ℝ) := by
        have hb := hbad
        rw [← hIc, ← hQN] at hb
        exact hb
      nlinarith [h1, hIc8, hIcpos, hq0, hQNpos, hc0, hc1, hqle]
    have hkey : c ^ 3 / 16 * (1 + N / (q : ℝ)) ≤ c ^ 2 * N / (4 * (q : ℝ)) := by
      rw [← sub_nonneg]
      have hexp : c ^ 2 * N / (4 * (q : ℝ)) - c ^ 3 / 16 * (1 + N / (q : ℝ))
          = (c ^ 2 * (4 * N - c * ((q : ℝ) + N))) / (16 * (q : ℝ)) := by
        field_simp
        ring
      rw [hexp]
      have h1 : c * ((q : ℝ) + N) ≤ 4 * N := by
        have h2 := mul_le_mul_of_nonneg_right hc1 (le_of_lt hq0)
        nlinarith [h2, hqle, hc1, hc0, hN1]
      have hnum : 0 ≤ 4 * N - c * ((q : ℝ) + N) := by linarith
      positivity
    have hscalar : (c ^ 3 / 16) * (1 + N / (q : ℝ)) * QN
        ≤ (c ^ 2 * N / (4 * (q : ℝ))) * QN := by
      have h := mul_le_mul_of_nonneg_right hkey (le_of_lt hQNpos)
      linarith
    have hmid : (c ^ 2 * N / (4 * (q : ℝ))) * QN ≤ (c * QN / 2) * (μ / 2) := by
      have h2 : c * N / (q : ℝ) ≤ μ := hμc
      have h3 : c * (c * N / (q : ℝ)) / 4 ≤ c * μ / 4 := by nlinarith [h2, hc0]
      have h4 : (c ^ 2 * N / (4 * (q : ℝ))) = c * (c * N / (q : ℝ)) / 4 := by
        field_simp
      have h5 : (c * μ / 4) * QN = (c * QN / 2) * (μ / 2) := by ring
      rw [h4, ← h5]
      exact mul_le_mul_of_nonneg_right h3 (le_of_lt hQNpos)
    have hstep : (c * QN / 2) * (μ / 2) ≤ ((fullSum A I).card : ℝ) := by
      have h1 : c * QN / 2
          ≤ Ac - ((A.filter (fun a => 2 * q * XI I a < I.card)).card : ℝ) := by linarith
      have h2 : 0 ≤ μ / 2 := by linarith
      calc (c * QN / 2) * (μ / 2)
          ≤ (Ac - ((A.filter (fun a => 2 * q * XI I a < I.card)).card : ℝ)) * (μ / 2) := by
            nlinarith [h1, h2]
        _ ≤ ((fullSum A I).card : ℝ) := hlow
    linarith [hscalar, hmid, hstep]
  · have hcase' : c * μ < 8 := not_le.mp hcase
    have h2 : c * Ic < 8 * (q : ℝ) := by
      have h1 : c * Ic / (q : ℝ) = c * μ := by rw [hμ]; ring
      have h2' : c * Ic / (q : ℝ) < 8 := by rw [h1]; exact hcase'
      have h3 := mul_lt_mul_of_pos_right h2' hq0
      rwa [div_mul_cancel₀ _ (ne_of_gt hq0)] at h3
    have h3 : c * N ≤ Ic := hI
    have h4 : c ^ 2 * N ≤ 8 * (q : ℝ) := by
      have h4a : c * (c * N) ≤ c * Ic := mul_le_mul_of_nonneg_left h3 (le_of_lt hc0)
      have h4b : c ^ 2 * N = c * (c * N) := by ring
      linarith
    have h5 : c ^ 2 * (q : ℝ) ≤ (q : ℝ) := by
      have hc2 : c ^ 2 ≤ 1 := by nlinarith [hc1, hc0]
      calc c ^ 2 * (q : ℝ) ≤ 1 * (q : ℝ) := mul_le_mul_of_nonneg_right hc2 (le_of_lt hq0)
        _ = (q : ℝ) := one_mul _
    have h6 : c ^ 2 * ((q : ℝ) + N) ≤ 16 * (q : ℝ) := by
      have h7 : c ^ 2 * ((q : ℝ) + N) = c ^ 2 * (q : ℝ) + c ^ 2 * N := by ring
      rw [h7]
      linarith
    have hkey : c ^ 3 / 16 * (1 + N / (q : ℝ)) ≤ c := by
      rw [← sub_nonneg]
      have hexp : c - c ^ 3 / 16 * (1 + N / (q : ℝ))
          = (c * (16 * (q : ℝ) - c ^ 2 * ((q : ℝ) + N))) / (16 * (q : ℝ)) := by
        field_simp
      rw [hexp]
      have hnum : 0 ≤ 16 * (q : ℝ) - c ^ 2 * ((q : ℝ) + N) := by linarith
      positivity
    have hxf : (c ^ 3 / 16) * (1 + N / (q : ℝ)) * QN ≤ c * QN := by
      have h := mul_le_mul_of_nonneg_right hkey (le_of_lt hQNpos)
      linarith
    linarith [hxf, hAc', hcast]
/-- The original `c^3/32` lower-bound interface, derived from the stronger estimate. -/
theorem lower_bound {m q : ℕ} (hq : 2 ≤ q) {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (A : Finset (Fin (m + 1 + 1) → Fin q)) (I : Finset (Fin (m + 1 + 1)))
    (hA : c * (q : ℝ) ^ (m + 1 + 1) ≤ (A.card : ℝ))
    (hI : c * ((m + 1 + 1 : ℕ) : ℝ) ≤ (I.card : ℝ)) :
    (c ^ 3 / 32) * (1 + ((m + 1 + 1 : ℕ) : ℝ) / (q : ℝ)) * (q : ℝ) ^ (m + 1 + 1)
      ≤ ((fullSum A I).card : ℝ) := by
  have hcoef : c ^ 3 / 32 ≤ c ^ 3 / 16 := by
    have hc : 0 ≤ c ^ 3 := by positivity
    linarith
  have hpos : 0 ≤ (1 + ((m + 1 + 1 : ℕ) : ℝ) / (q : ℝ)) * (q : ℝ) ^ (m + 1 + 1) := by
    positivity
  calc
    (c ^ 3 / 32) * (1 + ((m + 1 + 1 : ℕ) : ℝ) / (q : ℝ)) * (q : ℝ) ^ (m + 1 + 1) =
        (c ^ 3 / 32) * ((1 + ((m + 1 + 1 : ℕ) : ℝ) / (q : ℝ)) * (q : ℝ) ^ (m + 1 + 1)) := by ring
    _ ≤ (c ^ 3 / 16) * ((1 + ((m + 1 + 1 : ℕ) : ℝ) / (q : ℝ)) * (q : ℝ) ^ (m + 1 + 1)) :=
      mul_le_mul_of_nonneg_right hcoef hpos
    _ = (c ^ 3 / 16) * (1 + ((m + 1 + 1 : ℕ) : ℝ) / (q : ℝ)) * (q : ℝ) ^ (m + 1 + 1) := by ring
    _ ≤ ((fullSum A I).card : ℝ) := lower_bound_strong hq hc0 hc1 A I hA hI


/-- The pairs the graph keeps: those whose digit is not maximal. -/
def graphPairs {n q : ℕ} (A : Finset (Fin n → Fin q)) (I : Finset (Fin n)) :
    Finset ((Fin n → Fin q) × Fin n) :=
  (A.product I).filter (fun p => (p.1 p.2).val ≤ q - 2)

/-- The kept pairs are the complement of the maximal-digit pairs. -/
theorem graphPairs_eq_sdiff {n q : ℕ} (hq : 2 ≤ q) (A : Finset (Fin n → Fin q))
    (I : Finset (Fin n)) : graphPairs A I = A.product I \ maxPairs A I := by
  ext p
  simp only [graphPairs, maxPairs, Finset.mem_filter, Finset.mem_sdiff]
  constructor
  · rintro ⟨hp, hle⟩
    refine ⟨hp, fun hmem => ?_⟩
    have hne : (p.1 p.2).val = q - 1 := hmem.2
    have := (p.1 p.2).isLt
    omega
  · rintro ⟨hp, hnot⟩
    refine ⟨hp, ?_⟩
    have hne : (p.1 p.2).val ≠ q - 1 := fun h => hnot ⟨hp, h⟩
    have := (p.1 p.2).isLt
    omega

/-- **Inclusion–exclusion upper bound.** The full sumset exceeds the restricted one by at most
the number of dropped pairs. -/
theorem fullSum_card_le {n q : ℕ} (A : Finset (Fin n → Fin q)) (I : Finset (Fin n)) :
    (fullSum A I).card
      ≤ (graphSum A I).card + ((A.product I).card - (graphPairs A I).card) := by
  have hsub : graphPairs A I ⊆ A.product I := Finset.filter_subset _ _
  have hunion : graphPairs A I ∪ (A.product I \ graphPairs A I) = A.product I :=
    Finset.union_sdiff_of_subset hsub
  have hfull : fullSum A I
      = graphSum A I ∪ ((A.product I \ graphPairs A I).image (fun p => addE p.1 p.2)) := by
    have h1 : fullSum A I = (A.product I).image (fun p => addE p.1 p.2) := rfl
    have h2 : graphSum A I = (graphPairs A I).image (fun p => addE p.1 p.2) := rfl
    rw [h1, h2, ← Finset.image_union]
    congr 1
    exact hunion.symm
  have hcard : (A.product I \ graphPairs A I).card
      = (A.product I).card - (graphPairs A I).card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
  have hmain : (fullSum A I).card
      ≤ (graphSum A I).card + (A.product I \ graphPairs A I).card := by
    rw [hfull]
    calc (graphSum A I ∪ ((A.product I \ graphPairs A I).image (fun p => addE p.1 p.2))).card
        ≤ (graphSum A I).card
            + ((A.product I \ graphPairs A I).image (fun p => addE p.1 p.2)).card :=
          Finset.card_union_le _ _
      _ ≤ (graphSum A I).card + (A.product I \ graphPairs A I).card :=
          Nat.add_le_add_left Finset.card_image_le _
  rw [hcard] at hmain
  exact hmain


/-- The digit image of the box. -/
def digitImage (n q : ℕ) : Finset (Fin n → ℕ) :=
  (Finset.univ : Finset (Fin n → Fin q)).image (fun a j => (a j).val)

theorem card_digitImage (n q : ℕ) : (digitImage n q).card = q ^ n := by
  rw [digitImage, Finset.card_image_of_injective _ ?_, card_box]
  intro a a' h
  funext j
  exact Fin.ext (congrFun h j)

theorem zero_mem_digitImage (n q : ℕ) (hq : 0 < q) : (0 : Fin n → ℕ) ∈ digitImage n q := by
  simp only [digitImage, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun _ => ⟨0, hq⟩, by funext j; rfl⟩

theorem addE_mem_digitImage {n q : ℕ} (hq : 2 ≤ q) {a : Fin n → Fin q} {i : Fin n}
    (h : (a i).val ≤ q - 2) : addE a i ∈ digitImage n q := by
  classical
  simp only [digitImage, Finset.mem_image, Finset.mem_univ, true_and]
  have hi : (a i).val + 1 < q := by have h' := (a i).isLt; omega
  refine ⟨Function.update a i ⟨(a i).val + 1, hi⟩, ?_⟩
  funext j
  show ((Function.update a i ⟨(a i).val + 1, hi⟩) j).val = addE a i j
  by_cases hj : j = i
  · subst hj
    simp [addE]
  · rw [Function.update_of_ne hj, addE_of_ne hj]

theorem graphSum_subset_digitImage {n q : ℕ} (hq : 2 ≤ q) (A : Finset (Fin n → Fin q))
    (I : Finset (Fin n)) : graphSum A I ⊆ digitImage n q := by
  intro x hx
  simp only [graphSum, Finset.mem_image, Finset.mem_filter] at hx
  obtain ⟨p, ⟨-, hp2⟩, rfl⟩ := hx
  exact addE_mem_digitImage hq hp2

theorem zero_not_mem_graphSum {n q : ℕ} (A : Finset (Fin n → Fin q)) (I : Finset (Fin n)) :
    (0 : Fin n → ℕ) ∉ graphSum A I := by
  intro hx
  simp only [graphSum, Finset.mem_image, Finset.mem_filter] at hx
  obtain ⟨p, -, hp⟩ := hx
  have h2 := congrFun hp p.2
  rw [addE_self] at h2
  simp only [Pi.zero_apply] at h2
  omega

/-- The restricted sumset of the full box with the full basis is strictly smaller than the box:
this is the `K = 1` case. -/
theorem graphSum_card_lt (n q : ℕ) (hq : 2 ≤ q) :
    (graphSum (Finset.univ : Finset (Fin n → Fin q)) (Finset.univ : Finset (Fin n))).card < q ^ n := by
  have hsub := graphSum_subset_digitImage hq (Finset.univ : Finset (Fin n → Fin q))
    (Finset.univ : Finset (Fin n))
  have hssub : graphSum (Finset.univ : Finset (Fin n → Fin q)) (Finset.univ : Finset (Fin n))
      ⊂ digitImage n q :=
    Finset.ssubset_iff_of_subset hsub |>.mpr
      ⟨0, zero_mem_digitImage n q (by omega), zero_not_mem_graphSum _ _⟩
  calc (graphSum (Finset.univ : Finset (Fin n → Fin q)) (Finset.univ : Finset (Fin n))).card
      < (digitImage n q).card := Finset.card_lt_card hssub
    _ = q ^ n := card_digitImage n q


theorem pow_succ_sub (m q : ℕ) (hq : 1 ≤ q) : q ^ (m + 1) - q ^ m = (q - 1) * q ^ m := by
  have h2 : q ^ m * q = q ^ m * (q - 1) + q ^ m := by
    have hq' : q = (q - 1) + 1 := by omega
    nth_rewrite 2 [hq']
    rw [Nat.mul_add, Nat.mul_one]
  have h : q ^ (m + 1) = q ^ m * (q - 1) + q ^ m := by
    rw [pow_succ]
    exact h2
  rw [h, Nat.add_sub_cancel, Nat.mul_comm]

/-- A fibre of the graph condition has `(q-1) q^m` points. -/
theorem card_fiber_le (m q : ℕ) (hq : 2 ≤ q) (i : Fin (m + 1)) :
    ((Finset.univ : Finset (Fin (m + 1) → Fin q)).filter (fun a => (a i).val ≤ q - 2)).card
      = (q - 1) * q ^ m := by
  have hsum : (Finset.univ.filter (fun a : Fin (m + 1) → Fin q => (a i).val = q - 1)).card
      + (Finset.univ.filter (fun a : Fin (m + 1) → Fin q => ¬ ((a i).val = q - 1))).card
      = (Finset.univ : Finset (Fin (m + 1) → Fin q)).card :=
    Finset.card_filter_add_card_filter_not _
  have h1 : (Finset.univ.filter (fun a : Fin (m + 1) → Fin q => ¬ ((a i).val = q - 1)))
      = Finset.univ.filter (fun a : Fin (m + 1) → Fin q => (a i).val ≤ q - 2) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have := (a i).isLt
    omega
  have h2 : (Finset.univ.filter (fun a : Fin (m + 1) → Fin q => ¬ ((a i).val = q - 1))).card
      = q ^ (m + 1) - q ^ m := by
    rw [card_max_fiber hq i, card_box] at hsum
    omega
  rw [← h1, h2, pow_succ_sub m q (by omega)]

/-- The number of edges of the graph on the full box. -/
theorem card_graphPairs_univ (m q : ℕ) (hq : 2 ≤ q) :
    (graphPairs (Finset.univ : Finset (Fin (m + 1) → Fin q))
        (Finset.univ : Finset (Fin (m + 1)))).card = (m + 1) * (q - 1) * q ^ m := by
  have hkey : (graphPairs (Finset.univ : Finset (Fin (m + 1) → Fin q))
      (Finset.univ : Finset (Fin (m + 1)))).card
      = ∑ i ∈ (Finset.univ : Finset (Fin (m + 1))),
          ((Finset.univ : Finset (Fin (m + 1) → Fin q)).filter
            (fun a => (a i).val ≤ q - 2)).card := by
    have h1 : (graphPairs (Finset.univ : Finset (Fin (m + 1) → Fin q))
        (Finset.univ : Finset (Fin (m + 1)))).card
        = ∑ p ∈ (Finset.univ : Finset (Fin (m + 1) → Fin q)).product
            (Finset.univ : Finset (Fin (m + 1))),
          (if (p.1 p.2).val ≤ q - 2 then (1 : ℕ) else 0) := by
      rw [graphPairs, Finset.card_filter]
    rw [h1, Finset.product_eq_sprod, Finset.sum_product, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.card_filter]
  rw [hkey, Finset.sum_congr rfl (fun i _ => card_fiber_le m q hq i), Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring


/-- The graph on the full box has density `1 - 1/q`. -/
theorem card_graphPairs_ge (m q : ℕ) (hq : 2 ≤ q) {ε : ℝ} (hε : 1 ≤ ε * (q : ℝ)) :
    (1 - ε) * ((q : ℝ) ^ (m + 1) * ((m : ℝ) + 1))
      ≤ ((graphPairs (Finset.univ : Finset (Fin (m + 1) → Fin q))
          (Finset.univ : Finset (Fin (m + 1)))).card : ℝ) := by
  have hq0 : (0 : ℝ) < (q : ℝ) := by
    have hq' : (0 : ℕ) < q := by omega
    exact_mod_cast hq'
  have hpow : (q : ℝ) ^ (m + 1) = (q : ℝ) ^ m * (q : ℝ) := pow_succ ..
  have hqm : (0 : ℝ) < (q : ℝ) ^ m := pow_pos hq0 m
  have hstep : (1 - ε) * (q : ℝ) ≤ (q : ℝ) - 1 := by nlinarith [hε]
  have hcard : ((graphPairs (Finset.univ : Finset (Fin (m + 1) → Fin q))
      (Finset.univ : Finset (Fin (m + 1)))).card : ℝ)
      = ((m : ℝ) + 1) * ((q : ℝ) - 1) * (q : ℝ) ^ m := by
    rw [card_graphPairs_univ m q hq]
    have h1 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    have h2 : ((q ^ m : ℕ) : ℝ) = (q : ℝ) ^ m := by push_cast; ring
    have h3 : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ q)]
      norm_num
    rw [Nat.cast_mul, Nat.cast_mul, h1, h2, h3]
  rw [hcard, hpow]
  have hpos : (0 : ℝ) ≤ (q : ℝ) ^ m * ((m : ℝ) + 1) := by positivity
  nlinarith [hstep, hpos, hqm]

/-- The whole box and the whole basis already give the matching upper bound. -/
theorem fullSum_univ_card_le (m q : ℕ) (hq : 2 ≤ q) {ε : ℝ} (hε : 1 ≤ ε * (q : ℝ)) :
    ((fullSum (Finset.univ : Finset (Fin (m + 1) → Fin q))
        (Finset.univ : Finset (Fin (m + 1)))).card : ℝ)
      ≤ (1 + ε * ((m : ℝ) + 1)) * (q : ℝ) ^ (m + 1) := by
  have hq0 : (0 : ℝ) < (q : ℝ) := by
    have hq' : (0 : ℕ) < q := by omega
    exact_mod_cast hq'
  have key := fullSum_card_le (Finset.univ : Finset (Fin (m + 1) → Fin q))
    (Finset.univ : Finset (Fin (m + 1)))
  have hprod : ((Finset.univ : Finset (Fin (m + 1) → Fin q)).product
      (Finset.univ : Finset (Fin (m + 1)))).card = q ^ (m + 1) * (m + 1) := by
    rw [Finset.product_eq_sprod, Finset.card_product, card_box]
    simp
  rw [hprod] at key
  have hle : (graphPairs (Finset.univ : Finset (Fin (m + 1) → Fin q))
      (Finset.univ : Finset (Fin (m + 1)))).card ≤ q ^ (m + 1) * (m + 1) := by
    rw [← hprod]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  have hgs : (graphSum (Finset.univ : Finset (Fin (m + 1) → Fin q))
      (Finset.univ : Finset (Fin (m + 1)))).card < q ^ (m + 1) := graphSum_card_lt (m + 1) q hq
  have hgsR : ((graphSum (Finset.univ : Finset (Fin (m + 1) → Fin q))
      (Finset.univ : Finset (Fin (m + 1)))).card : ℝ) < (q : ℝ) ^ (m + 1) := by
    have h1 : ((graphSum (Finset.univ : Finset (Fin (m + 1) → Fin q))
        (Finset.univ : Finset (Fin (m + 1)))).card : ℝ) < ((q ^ (m + 1) : ℕ) : ℝ) := by
      exact_mod_cast hgs
    have h2 : ((q ^ (m + 1) : ℕ) : ℝ) = (q : ℝ) ^ (m + 1) := by push_cast; ring
    linarith [h1, h2]
  have hcast : ((fullSum (Finset.univ : Finset (Fin (m + 1) → Fin q))
      (Finset.univ : Finset (Fin (m + 1)))).card : ℝ)
      ≤ ((graphSum (Finset.univ : Finset (Fin (m + 1) → Fin q))
        (Finset.univ : Finset (Fin (m + 1)))).card : ℝ)
        + (((q ^ (m + 1) * (m + 1) : ℕ) : ℝ)
          - ((graphPairs (Finset.univ : Finset (Fin (m + 1) → Fin q))
            (Finset.univ : Finset (Fin (m + 1)))).card : ℝ)) := by
    have h1 : (((graphSum (Finset.univ : Finset (Fin (m + 1) → Fin q))
        (Finset.univ : Finset (Fin (m + 1)))).card
          + (q ^ (m + 1) * (m + 1) - (graphPairs (Finset.univ : Finset (Fin (m + 1) → Fin q))
            (Finset.univ : Finset (Fin (m + 1)))).card) : ℕ) : ℝ)
        = ((graphSum (Finset.univ : Finset (Fin (m + 1) → Fin q))
          (Finset.univ : Finset (Fin (m + 1)))).card : ℝ)
          + (((q ^ (m + 1) * (m + 1) : ℕ) : ℝ)
            - ((graphPairs (Finset.univ : Finset (Fin (m + 1) → Fin q))
              (Finset.univ : Finset (Fin (m + 1)))).card : ℝ)) := by
      rw [Nat.cast_add, Nat.cast_sub hle]
    calc ((fullSum (Finset.univ : Finset (Fin (m + 1) → Fin q))
        (Finset.univ : Finset (Fin (m + 1)))).card : ℝ)
        ≤ _ := by exact_mod_cast key
      _ = _ := h1
  have hpairR : ((graphPairs (Finset.univ : Finset (Fin (m + 1) → Fin q))
      (Finset.univ : Finset (Fin (m + 1)))).card : ℝ)
      = ((m : ℝ) + 1) * ((q : ℝ) - 1) * (q : ℝ) ^ m := by
    rw [card_graphPairs_univ m q hq]
    have h1 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    have h2 : ((q ^ m : ℕ) : ℝ) = (q : ℝ) ^ m := by push_cast; ring
    have h3 : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ q)]
      norm_num
    rw [Nat.cast_mul, Nat.cast_mul, h1, h2, h3]
  rw [hpairR] at hcast
  have hcastR : ((q ^ (m + 1) * (m + 1) : ℕ) : ℝ)
      = (q : ℝ) ^ (m + 1) * ((m : ℝ) + 1) := by
    rw [Nat.cast_mul]
    have h1 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    have h2 : ((q ^ (m + 1) : ℕ) : ℝ) = (q : ℝ) ^ (m + 1) := by push_cast; ring
    rw [h1, h2]
  rw [hcastR] at hcast
  have hpow : (q : ℝ) ^ (m + 1) = (q : ℝ) ^ m * (q : ℝ) := pow_succ ..
  rw [hpow] at hcast
  have hqm : (0 : ℝ) < (q : ℝ) ^ m := pow_pos hq0 m
  have hm1 : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
  have hexp : (1 + ε * ((m : ℝ) + 1)) * ((q : ℝ) ^ m * (q : ℝ))
      = (q : ℝ) ^ m * (q : ℝ) + ε * (((m : ℝ) + 1) * ((q : ℝ) ^ m * (q : ℝ))) := by ring
  rw [hpow, hexp]
  have hmid : ((m : ℝ) + 1) * ((q : ℝ) - 1) * (q : ℝ) ^ m
      = ((m : ℝ) + 1) * ((q : ℝ) ^ m * (q : ℝ)) - ((m : ℝ) + 1) * (q : ℝ) ^ m := by ring
  rw [hmid] at hcast
  have hbig : ((m : ℝ) + 1) * (q : ℝ) ^ m
      ≤ ε * (((m : ℝ) + 1) * ((q : ℝ) ^ m * (q : ℝ))) := by
    have h2 : 0 ≤ ((m : ℝ) + 1) * (q : ℝ) ^ m := by positivity
    nlinarith [h2, hε, hq0]
  linarith [hcast, hgsR, hbig]


/-- The rectangle bound in the ranked `ε` form. -/
theorem example_rectangle_lower (m q : ℕ) (hq : 2 ≤ q) {c ε : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hεq : ε * (q : ℝ) ≤ 1)
    (A : Finset (Fin (m + 1 + 1) → Fin q)) (I : Finset (Fin (m + 1 + 1)))
    (hA : c * (q : ℝ) ^ (m + 1 + 1) ≤ (A.card : ℝ))
    (hI : c * ((m + 1 + 1 : ℕ) : ℝ) ≤ (I.card : ℝ)) :
    (c ^ 3 / 32) * (1 + ε * ((m + 1 + 1 : ℕ) : ℝ)) * (q : ℝ) ^ (m + 1 + 1)
      ≤ ((fullSum A I).card : ℝ) := by
  have hq0 : (0 : ℝ) < (q : ℝ) := by
    have hq' : (0 : ℕ) < q := by omega
    exact_mod_cast hq'
  have hN : (0 : ℝ) ≤ ((m + 1 + 1 : ℕ) : ℝ) := by positivity
  have h1 : ε * ((m + 1 + 1 : ℕ) : ℝ) ≤ ((m + 1 + 1 : ℕ) : ℝ) / (q : ℝ) := by
    have h2 : ε ≤ 1 / (q : ℝ) := by
      rw [le_div_iff₀ hq0]
      linarith
    have h3 := mul_le_mul_of_nonneg_right h2 hN
    calc ε * ((m + 1 + 1 : ℕ) : ℝ) ≤ (1 / (q : ℝ)) * ((m + 1 + 1 : ℕ) : ℝ) := h3
      _ = ((m + 1 + 1 : ℕ) : ℝ) / (q : ℝ) := by ring
  have hkey : (c ^ 3 / 32) * (1 + ε * ((m + 1 + 1 : ℕ) : ℝ)) * (q : ℝ) ^ (m + 1 + 1)
      ≤ (c ^ 3 / 32) * (1 + ((m + 1 + 1 : ℕ) : ℝ) / (q : ℝ))
        * (q : ℝ) ^ (m + 1 + 1) := by
    have hQ : (0 : ℝ) ≤ (c ^ 3 / 32) * (q : ℝ) ^ (m + 1 + 1) := by positivity
    nlinarith [h1, hQ]
  exact le_trans hkey (lower_bound hq hc0 hc1 A I hA hI)

/-- **The negative answer with no uniform constants.** For every `0 < δ < 1`, every retention
`c ∈ (0,1]` and every proposed constant `C`, there is a digit-box example whose graph is
`δ`-dense, whose restricted sumset is strictly smaller than `|A|` (so `K = 1` applies strictly),
and for which *every* rectangle of relative sizes at least `c` has full sumset larger than `C|A|`. -/
theorem no_uniform_constants (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (c C : ℝ) (hc0 : 0 < c)
    (hc1 : c ≤ 1) :
    ∃ (m q : ℕ), ∃ (_ : 2 ≤ q),
      (1 - δ) * ((q : ℝ) ^ (m + 1 + 1) * ((m : ℝ) + 1 + 1))
          ≤ ((graphPairs (Finset.univ : Finset (Fin (m + 1 + 1) → Fin q))
            (Finset.univ : Finset (Fin (m + 1 + 1)))).card : ℝ) ∧
      ((graphSum (Finset.univ : Finset (Fin (m + 1 + 1) → Fin q))
        (Finset.univ : Finset (Fin (m + 1 + 1)))).card : ℝ) < (q : ℝ) ^ (m + 1 + 1) ∧
      (∀ (A : Finset (Fin (m + 1 + 1) → Fin q)) (I : Finset (Fin (m + 1 + 1))),
        c * (q : ℝ) ^ (m + 1 + 1) ≤ (A.card : ℝ) →
        c * ((m + 1 + 1 : ℕ) : ℝ) ≤ (I.card : ℝ) →
        C * (q : ℝ) ^ (m + 1 + 1) < ((fullSum A I).card : ℝ)) := by
  obtain ⟨q, hq2, hqδ⟩ : ∃ q : ℕ, 2 ≤ q ∧ 1 ≤ δ * (q : ℝ) := by
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / δ)
    refine ⟨max k 2, le_max_right _ _, ?_⟩
    have hk2 : (2 : ℝ) ≤ (max k 2 : ℕ) := by
      have : (2 : ℕ) ≤ max k 2 := le_max_right _ _
      exact_mod_cast this
    have hkd : 1 / δ ≤ (k : ℝ) := le_of_lt hk
    have hkk : (k : ℝ) ≤ (max k 2 : ℕ) := by
      have : k ≤ max k 2 := le_max_left _ _
      exact_mod_cast this
    have h1 : (1 : ℝ) ≤ δ * (1 / δ) := by
      rw [mul_one_div, div_self (ne_of_gt hδ0)]
    have h2 : δ * (k : ℝ) ≤ δ * (max k 2 : ℕ) := by
      exact mul_le_mul_of_nonneg_left hkk (le_of_lt hδ0)
    nlinarith [h1, h2, hkd, le_of_lt hδ0]
  obtain ⟨m, hm⟩ : ∃ m : ℕ,
      C < (c ^ 3 / 32) * (1 + (((m + 1 + 1 : ℕ) : ℝ)) / (q : ℝ)) := by
    obtain ⟨m, hm⟩ := exists_nat_gt ((C * 32 / c ^ 3) * (q : ℝ) + 1)
    refine ⟨m, ?_⟩
    have hq0 : (0 : ℝ) < (q : ℝ) := by
      have : (0 : ℕ) < q := by omega
      exact_mod_cast this
    have hc3 : 0 < c ^ 3 := by positivity
    have hm' : (C * 32 / c ^ 3) * (q : ℝ) + 1 ≤ ((m + 1 + 1 : ℕ) : ℝ) := by
      have h1 : ((m : ℝ)) > (C * 32 / c ^ 3) * (q : ℝ) + 1 := hm
      have : (2 : ℝ) ≤ ((2 : ℕ) : ℝ) := by norm_num
      push_cast
      linarith
    have hdiv : C * 32 / c ^ 3 < ((m + 1 + 1 : ℕ) : ℝ) / (q : ℝ) := by
      have hX : (C * 32 / c ^ 3) * (q : ℝ) < ((m + 1 + 1 : ℕ) : ℝ) := by linarith [hm']
      have hEq : ((C * 32 / c ^ 3) * (q : ℝ)) / (q : ℝ) = C * 32 / c ^ 3 := by
        field_simp
      rw [← hEq]
      exact div_lt_div_of_pos_right hX hq0
    have hstep : (c ^ 3 / 32) * (1 + C * 32 / c ^ 3) = c ^ 3 / 32 + C := by
      field_simp
    have hpos : 0 < c ^ 3 / 32 := by positivity
    calc C < (c ^ 3 / 32) * (1 + C * 32 / c ^ 3) := by
          rw [hstep]
          linarith
      _ ≤ (c ^ 3 / 32) * (1 + ((m + 1 + 1 : ℕ) : ℝ) / (q : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hpos)
          linarith [hdiv]
  refine ⟨m, q, hq2, ?_, ?_, ?_⟩
  · have hdens := card_graphPairs_ge (m + 1) q hq2 (ε := δ) hqδ
    convert hdens using 2
    push_cast
    ring
  · have := graphSum_card_lt (m + 1 + 1) q hq2
    have h1 : ((graphSum (Finset.univ : Finset (Fin (m + 1 + 1) → Fin q))
        (Finset.univ : Finset (Fin (m + 1 + 1)))).card : ℝ) < ((q ^ (m + 1 + 1) : ℕ) : ℝ) := by
      exact_mod_cast this
    have h2 : ((q ^ (m + 1 + 1) : ℕ) : ℝ) = (q : ℝ) ^ (m + 1 + 1) := by push_cast; ring
    linarith [h1, h2]
  · intro A I hA hI
    have hlow := lower_bound (m := m) (q := q) hq2 hc0 hc1 A I hA hI
    have hQ : (0 : ℝ) < (q : ℝ) ^ (m + 1 + 1) := by
      have hq0 : (0 : ℝ) < (q : ℝ) := by
        have hq' : (0 : ℕ) < q := by omega
        exact_mod_cast hq'
      positivity
    nlinarith [mul_lt_mul_of_pos_right hm hQ, hlow]

end KiwiLean.S0369

#print axioms KiwiLean.S0369.card_graphPairs_ge
#print axioms KiwiLean.S0369.fullSum_univ_card_le
#print axioms KiwiLean.S0369.example_rectangle_lower
#print axioms KiwiLean.S0369.no_uniform_constants
#print axioms KiwiLean.S0369.card_graphPairs_univ
#print axioms KiwiLean.S0369.graphSum_card_lt
#print axioms KiwiLean.S0369.variance_bound
#print axioms KiwiLean.S0369.bad_card_bound
#print axioms KiwiLean.S0369.good_lower
#print axioms KiwiLean.S0369.lower_bound_strong
#print axioms KiwiLean.S0369.lower_bound
#print axioms KiwiLean.S0369.fullSum_card_le
