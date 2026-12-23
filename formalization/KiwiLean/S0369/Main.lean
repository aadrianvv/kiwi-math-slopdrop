import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Card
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

end KiwiLean.S0369

#print axioms KiwiLean.S0369.card_box
#print axioms KiwiLean.S0369.card_fiber
#print axioms KiwiLean.S0369.addE_inj_core
#print axioms KiwiLean.S0369.card_maxPairs
