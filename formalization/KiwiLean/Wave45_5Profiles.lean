module

public import KiwiLean.Wave45_5Layers
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.List.Sort

import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! The signed layer calculation for the degree profiles used by the finite
replay, and its specialization to actual graph degrees. -/

@[expose] public section
namespace KiwiLean.Wave45_5

open Finset

/-- The minimum possible order of a simple planar graph with `m ≥ 10` edges. -/
def minimumOrder (m : ℕ) : ℕ := (m + 8) / 3

/-- The replay's basic table, restricted to graphs of minimum order. -/
def minimalAnswer (m : ℕ) : ℕ := if m = 26 then 120 else answer m

theorem minimalAnswer_le_answer (m : ℕ) : minimalAnswer m ≤ answer m := by
  by_cases hm : m = 26
  · subst m
    decide
  · simp [minimalAnswer, hm]

/-- The three larger-order degree profiles retained by the finite replay. -/
def ResidualProfile (m : ℕ) (degrees : List ℕ) : Prop :=
  (m = 23 ∧ degrees = List.replicate 8 5 ++ [4, 1, 1]) ∨
  (m = 26 ∧ degrees = List.replicate 10 5 ++ [1, 1]) ∨
  (m = 29 ∧ degrees = List.replicate 11 5 ++ [2, 1])

/-- Necessary numerical restrictions used to enumerate the larger orders. -/
def AdmissibleProfile (m : ℕ) (degrees : List ℕ) : Prop :=
  minimumOrder m < degrees.length ∧ degrees.length ≤ m + 1 ∧
    degrees.SortedGE ∧ degrees.sum = 2 * m ∧
    ∀ d ∈ degrees, 0 < d ∧ d ≤ m ∧ d < degrees.length

/-- The bound for one integer threshold of the C++ layer calculation. Empty
high sides contribute zero since the replay ends at the largest degree. -/
def profileLayer (m t : ℕ) (degrees : List ℕ) : ℤ :=
  let high := degrees.filter fun d => t ≤ d
  layerCap m high.length (degrees.length - high.length) high.sum

/-- The signed degree-only bound, with a layer for each positive threshold. -/
def profileBound (m : ℕ) (degrees : List ℕ) : ℤ :=
  ∑ t ∈ Icc 1 m, profileLayer m t degrees

/-- The finite assertion on numerical lists checked by the residual replay. -/
def FiniteProfileCheck : Prop :=
  ∀ m, 10 ≤ m → m ≤ 29 → ∀ degrees, AdmissibleProfile m degrees →
    profileBound m degrees ≤ (minimalAnswer m : ℤ) ∨ ResidualProfile m degrees

/-- The exact numerical bounds of the three residual profiles. -/
theorem profileBound_of_residual {m : ℕ} {degrees : List ℕ}
    (h : ResidualProfile m degrees) :
    profileBound m degrees = if m = 23 then 104 else if m = 26 then 122 else 138 := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide +kernel

section Graph

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Degrees of all vertices in nonincreasing order, retaining multiplicities. -/
noncomputable def degreeProfile : List ℕ :=
  (univ.toList.map (fun v => G.degree v)).mergeSort (· ≥ ·)

private theorem degreeProfile_perm : (degreeProfile G).Perm (univ.toList.map (fun v => G.degree v)) :=
  List.mergeSort_perm _ _

@[simp] theorem length_degreeProfile : (degreeProfile G).length = Fintype.card V := by
  rw [(degreeProfile_perm G).length_eq, List.length_map, length_toList, card_univ]

@[simp] theorem degree_mem_degreeProfile (v : V) : G.degree v ∈ degreeProfile G := by
  exact (degreeProfile_perm G).mem_iff.mpr (List.mem_map.mpr ⟨v, by simp, rfl⟩)

omit [Fintype V] in
private theorem toList_filter_perm (s : Finset V) (p : V → Prop) [DecidablePred p] :
    (s.toList.filter p).Perm (s.filter p).toList := by
  apply (List.perm_ext_iff_of_nodup (s.nodup_toList.filter _) (s.filter p).nodup_toList).mpr
  simp only [List.mem_filter, mem_toList, mem_filter, decide_eq_true_eq, implies_true]

private theorem degreeProfile_filter_perm (p : ℕ → Prop) [DecidablePred p] :
    ((degreeProfile G).filter p).Perm ((univ.filter fun v => p (G.degree v)).toList.map (fun v => G.degree v)) := by
  have hp := (degreeProfile_perm G).filter (fun d => decide (p d))
  rw [List.filter_map] at hp
  exact hp.trans ((toList_filter_perm univ (fun v => p (G.degree v))).map (fun v => G.degree v))

theorem count_degreeProfile (d : ℕ) :
    (degreeProfile G).count d = (univ.filter fun v => G.degree v = d).card := by
  have hp := (degreeProfile_filter_perm G (· = d)).length_eq
  rw [List.length_map, length_toList] at hp
  have hpred : (fun b : ℕ => (b == d)) = (fun b => decide (b = d)) := by
    funext b
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  simpa only [List.count_eq_length_filter, hpred] using hp

private theorem sum_degreeList (s : Finset V) :
    (s.toList.map (fun v => G.degree v)).sum = ∑ v ∈ s, G.degree v := by
  change ((s.toList : Multiset V).map (fun v => G.degree v)).sum = _
  rw [coe_toList, sum_eq_multiset_sum]

@[simp] theorem sum_degreeProfile : (degreeProfile G).sum = 2 * G.edgeFinset.card := by
  rw [(degreeProfile_perm G).sum_eq, sum_degreeList, G.sum_degrees_eq_twice_card_edges]

/-- Connectivity and the graph degree restrictions supply all hypotheses of
the list replay once the order exceeds the minimum. -/
theorem admissible_degreeProfile_of_connected (hconn : G.Connected)
    (hm : 10 ≤ G.edgeFinset.card) (hn : minimumOrder G.edgeFinset.card < Fintype.card V) :
    AdmissibleProfile G.edgeFinset.card (degreeProfile G) := by
  have hn' : 1 < Fintype.card V := by unfold minimumOrder at hn; omega
  let : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hn'
  refine ⟨?_, ?_, List.sortedGE_mergeSort, sum_degreeProfile G, ?_⟩
  · simpa only [length_degreeProfile] using hn
  · simpa only [length_degreeProfile, Nat.card_eq_fintype_card, SimpleGraph.edgeFinset_card]
      using hconn.card_vert_le_card_edgeSet_add_one
  · intro d hd
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp ((degreeProfile_perm G).mem_iff.mp hd)
    exact ⟨hconn.preconnected.degree_pos_of_nontrivial v, G.degree_le_card_edgeFinset v,
      (length_degreeProfile G).symm ▸ G.degree_lt_card_verts v⟩

variable [DecidableEq V]

omit [DecidableEq V] in
/-- Each numerical layer has the cardinality and degree sum of its vertex
cut in the actual graph. -/
theorem profileLayer_degreeProfile (t : ℕ) :
    profileLayer G.edgeFinset.card t (degreeProfile G) =
      layerCap G.edgeFinset.card (layerVertices G t).card
        (Fintype.card V - (layerVertices G t).card)
        (∑ v ∈ layerVertices G t, G.degree v) := by
  have hp := degreeProfile_filter_perm G (t ≤ ·)
  have hl := hp.length_eq
  rw [List.length_map, length_toList] at hl
  have hs := hp.sum_eq
  rw [sum_degreeList] at hs
  simp only [profileLayer, hl, hs, length_degreeProfile, layerVertices]

/-- The Euler cap on the whole graph gives the minimum-order cutoff used in
the two finite searches. -/
theorem minimumOrder_le_card (hEuler : EulerCap G) (hm : 10 ≤ G.edgeFinset.card) :
    minimumOrder G.edgeFinset.card ≤ Fintype.card V :=
  minimum_order_le_card G hEuler hm

/-- The degree-only bound is sound for the specialty of a connected graph
satisfying the induced-subgraph edge caps. -/
theorem specialty_le_profileBound (hconn : G.Connected) (hEuler : EulerCap G) :
    (specialty G : ℤ) ≤ profileBound G.edgeFinset.card (degreeProfile G) := by
  rw [specialty_eq_sum_layers G, Nat.cast_sum, profileBound]
  apply sum_le_sum
  intro t _
  rw [profileLayer_degreeProfile]
  exact layer_card_le G hconn hEuler t

/-- Larger-order graphs either satisfy the basic table or have one of its
three explicitly listed residual profiles. -/
theorem specialty_le_minimalAnswer_or_residual (check : FiniteProfileCheck)
    (hconn : G.Connected) (hEuler : EulerCap G) (hm₁ : 10 ≤ G.edgeFinset.card)
    (hm₂ : G.edgeFinset.card ≤ 29) (hn : minimumOrder G.edgeFinset.card < Fintype.card V) :
    specialty G ≤ minimalAnswer G.edgeFinset.card ∨
      ResidualProfile G.edgeFinset.card (degreeProfile G) := by
  rcases check G.edgeFinset.card hm₁ hm₂ _ (admissible_degreeProfile_of_connected G hconn hm₁ hn)
    with h | h
  · left
    exact_mod_cast (specialty_le_profileBound G hconn hEuler).trans h
  · exact Or.inr h

end Graph

#print axioms specialty_le_profileBound
#print axioms specialty_le_minimalAnswer_or_residual
#print axioms profileBound_of_residual

end KiwiLean.Wave45_5
