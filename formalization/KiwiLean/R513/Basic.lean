import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic

open scoped BigOperators
open Finset

namespace KiwiLean.R513

abbrev Edge := Finset (Fin 10)

def edges : Finset Edge := Finset.univ.erase ∅

def w : Fin 10 → ℤ := ![-4, -1, -16, -24, 18, -36, 13, 30, -15, 8]

def weight (e : Edge) : ℤ := ∑ i, w i * if i ∈ e then 1 else 0

def hole : Fin 10 → ℤ := ![162, 171, 126, 102, 228, 58, 211, 266, 129, 196]

def coeffNum (e : Edge) : ℤ :=
  if weight e > 0 then 2 else if weight e = 0 then 1 else 0

def degreeSeq (H : Finset Edge) : Fin 10 → ℕ :=
  fun i => (H.filter (fun e => i ∈ e)).card

def positiveEdges : Finset Edge := edges.filter (fun e => weight e > 0)

def zeroEdges : Finset Edge :=
  {{1, 3, 4, 5, 6, 7}, {2, 4, 6, 8}, {0, 3, 6, 7, 8},
    {0, 1, 2, 6, 9}, {0, 2, 4, 5, 7, 9}, {3, 4, 6, 8, 9},
    {1, 2, 3, 4, 7, 8, 9}, {0, 1, 4, 5, 7, 8, 9}, {5, 6, 7, 8, 9}}

def parityCoords : Finset (Fin 10) := {2, 5, 7, 8, 9}

def edgeParity (e : Edge) : ℤ := ∑ i ∈ parityCoords, if i ∈ e then 1 else 0

def vectorParity (x : Fin 10 → ℤ) : ℤ := ∑ i ∈ parityCoords, x i

theorem zeroEdges_eq : edges.filter (fun e => weight e = 0) = zeroEdges := by
  decide +kernel

theorem positiveWeight : (∑ e ∈ edges, max (weight e) 0) = 7089 := by
  decide +kernel

theorem hole_weight : (∑ i, w i * hole i) = 7089 := by
  decide +kernel

set_option maxHeartbeats 800000 in
theorem hole_certificate (i : Fin 10) :
    2 * hole i = ∑ e ∈ edges, coeffNum e * if i ∈ e then 1 else 0 := by
  fin_cases i <;> decide +kernel

theorem even_positiveEdgeParity : Even (∑ e ∈ positiveEdges, edgeParity e) := by
  decide +kernel

theorem even_zeroEdgeParity {e : Edge} (he : e ∈ edges) (hw : weight e = 0) :
    Even (edgeParity e) := by
  have hz : e ∈ zeroEdges := by
    rw [← zeroEdges_eq]
    exact Finset.mem_filter.mpr ⟨he, hw⟩
  simp only [zeroEdges, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem not_even_holeParity : ¬Even (vectorParity hole) := by
  decide +kernel

theorem degreeSeq_cast (H : Finset Edge) (i : Fin 10) :
    (degreeSeq H i : ℤ) = ∑ e ∈ H, if i ∈ e then 1 else 0 := by
  simp [degreeSeq]

theorem vectorParity_degreeSeq (H : Finset Edge) :
    vectorParity (fun i => (degreeSeq H i : ℤ)) = ∑ e ∈ H, edgeParity e := by
  simp_rw [vectorParity, edgeParity, degreeSeq_cast]
  rw [Finset.sum_comm]

theorem weighted_degree (H : Finset Edge) :
    (∑ i, w i * (degreeSeq H i : ℤ)) = ∑ e ∈ H, weight e := by
  calc
    (∑ i, w i * (degreeSeq H i : ℤ)) =
        ∑ i, ∑ e ∈ H, w i * (if i ∈ e then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [degreeSeq_cast, Finset.mul_sum]
    _ = ∑ e ∈ H, ∑ i, w i * (if i ∈ e then 1 else 0) := by
      rw [Finset.sum_comm]
    _ = ∑ e ∈ H, weight e := by rfl

def selectedWeight (H : Finset Edge) (e : Edge) : ℤ :=
  if e ∈ H then weight e else 0

theorem selectedWeight_le (H : Finset Edge) (e : Edge) :
    selectedWeight H e ≤ max (weight e) 0 := by
  unfold selectedWeight
  split_ifs
  · exact le_max_left _ _
  · exact le_max_right _ _

theorem sum_selectedWeight (H : Finset Edge) (hH : H ⊆ edges) :
    (∑ e ∈ edges, selectedWeight H e) = ∑ e ∈ H, weight e := by
  calc
    (∑ e ∈ edges, selectedWeight H e) = ∑ e ∈ H, selectedWeight H e := by
      symm
      apply Finset.sum_subset hH
      intro e _ he
      simp [selectedWeight, he]
    _ = ∑ e ∈ H, weight e := by
      apply Finset.sum_congr rfl
      intro e he
      simp [selectedWeight, he]

theorem realization_weight (H : Finset Edge)
    (hdeg : ∀ i, (degreeSeq H i : ℤ) = hole i) :
    (∑ e ∈ H, weight e) = 7089 := by
  rw [← weighted_degree H]
  calc
    (∑ i, w i * (degreeSeq H i : ℤ)) = ∑ i, w i * hole i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hdeg i]
    _ = 7089 := hole_weight

theorem forced_weight (H : Finset Edge) (hH : H ⊆ edges)
    (hdeg : ∀ i, (degreeSeq H i : ℤ) = hole i) {e : Edge} (he : e ∈ edges) :
    selectedWeight H e = max (weight e) 0 := by
  have hsum : (∑ e ∈ edges, selectedWeight H e) =
      ∑ e ∈ edges, max (weight e) 0 := by
    rw [sum_selectedWeight H hH, realization_weight H hdeg, positiveWeight]
  exact (Finset.sum_eq_sum_iff_of_le (fun e _ => selectedWeight_le H e)).mp hsum e he

theorem mem_of_pos_weight (H : Finset Edge) (hH : H ⊆ edges)
    (hdeg : ∀ i, (degreeSeq H i : ℤ) = hole i) {e : Edge}
    (he : e ∈ edges) (hw : weight e > 0) : e ∈ H := by
  by_contra hn
  have h := forced_weight H hH hdeg he
  rw [selectedWeight, ite_eq_right hn, max_eq_left hw.le] at h
  omega

theorem not_mem_of_neg_weight (H : Finset Edge) (hH : H ⊆ edges)
    (hdeg : ∀ i, (degreeSeq H i : ℤ) = hole i) {e : Edge}
    (he : e ∈ edges) (hw : weight e < 0) : e ∉ H := by
  intro hn
  have h := forced_weight H hH hdeg he
  rw [selectedWeight, ite_eq_left hn, max_eq_right hw.le] at h
  omega

theorem realizing_edges_eq (H : Finset Edge) (hH : H ⊆ edges)
    (hdeg : ∀ i, (degreeSeq H i : ℤ) = hole i) :
    H = positiveEdges ∪ H.filter (fun e => weight e = 0) := by
  ext e
  constructor
  · intro heH
    have he : e ∈ edges := hH heH
    by_cases hp : weight e > 0
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨he, hp⟩))
    · by_cases hz : weight e = 0
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨heH, hz⟩))
      · have hn : weight e < 0 := by omega
        exact False.elim (not_mem_of_neg_weight H hH hdeg he hn heH)
  · intro he
    rcases Finset.mem_union.mp he with hp | hz
    · have hp' := Finset.mem_filter.mp hp
      exact mem_of_pos_weight H hH hdeg hp'.1 hp'.2
    · exact (Finset.mem_filter.mp hz).1

theorem even_sum_of_even {s : Finset Edge} {f : Edge → ℤ}
    (h : ∀ e ∈ s, Even (f e)) : Even (∑ e ∈ s, f e) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      apply Even.add
      · exact h a (Finset.mem_insert_self a s)
      · apply ih
        intro e he
        exact h e (Finset.mem_insert_of_mem he)

theorem not_realizable (H : Finset Edge) (hH : H ⊆ edges)
    (hdeg : ∀ i, (degreeSeq H i : ℤ) = hole i) : False := by
  have hEdges := realizing_edges_eq H hH hdeg
  have hdisj : Disjoint positiveEdges (H.filter (fun e => weight e = 0)) := by
    rw [Finset.disjoint_left]
    intro e hp hz
    have hp' := Finset.mem_filter.mp hp
    have hz' := Finset.mem_filter.mp hz
    omega
  have hEven : Even (vectorParity (fun i => (degreeSeq H i : ℤ))) := by
    rw [vectorParity_degreeSeq, hEdges, Finset.sum_union hdisj]
    apply Even.add
    · exact even_positiveEdgeParity
    · apply even_sum_of_even
      intro e he
      have he' := Finset.mem_filter.mp he
      exact even_zeroEdgeParity (hH he'.1) he'.2
  apply not_even_holeParity
  have hvector : (fun i => (degreeSeq H i : ℤ)) = hole := by
    funext i
    exact hdeg i
  rw [hvector] at hEven
  exact hEven


end KiwiLean.R513
