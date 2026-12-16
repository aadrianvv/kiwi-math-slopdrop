import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Common-neighbor statistics of a finite regular graph

All sums in the disagreement and triangle statistics are ordered.
The common-neighbor deficit used for partitioning is nonnegative, and
its linear counterpart sums to precisely the square of the degree.
-/

set_option autoImplicit false
noncomputable section
open Finset
namespace KiwiLean.R552.Switch

variable {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ}

def common (a b : V) : ℝ := ((G.neighborFinset a ∩ G.neighborFinset b).card : ℝ)

def triangles : ℝ := ∑ a, ∑ u ∈ G.neighborFinset a, common G a u

def deficitAt (d : ℕ) (a : V) : ℝ := ∑ b, common G a b * (d - common G a b)

def deficit (d : ℕ) : ℝ := ∑ a, deficitAt G d a

def sigma (u v a : V) : ℝ :=
  (if G.Adj u a then 1 else 0) - (if G.Adj v a then 1 else 0)

def discrepancy (u v : V) : ℝ :=
  ∑ a, ∑ b, common G a b * (sigma G u v a - sigma G u v b)^2

def totalDiscrepancy : ℝ := ∑ u, ∑ v ∈ G.neighborFinset u, discrepancy G u v

lemma common_symm (a b : V) : common G b a = common G a b := by
  unfold common
  rw [inter_comm]

lemma common_nonneg (a b : V) : 0 ≤ common G a b := Nat.cast_nonneg _

lemma common_le (hr : G.IsRegularOfDegree d) (a b : V) : common G a b ≤ d := by
  unfold common
  exact_mod_cast (card_le_card (inter_subset_left (s₁ := G.neighborFinset a)
      (s₂ := G.neighborFinset b))).trans_eq ((G.card_neighborFinset_eq_degree a).trans (hr.degree_eq a))

lemma common_ite (a b : V) :
    common G a b = ∑ z, if G.Adj a z ∧ G.Adj b z then 1 else 0 := by
  rw [sum_boole,common]
  congr 2
  ext z
  simp

lemma common_row (hr : G.IsRegularOfDegree d) (a : V) : ∑ b, common G a b = (d:ℝ)^2 := by
  have he (b : V) :
      common G a b = ∑ u ∈ G.neighborFinset a, if G.Adj u b then 1 else 0 := by
    rw [sum_boole,common]
    congr 2
    ext z
    simp [G.adj_comm b]
  have hc (u : V) : (∑ b, if G.Adj u b then (1:ℝ) else 0) = d := by
    have hu : univ.filter (G.Adj u) = G.neighborFinset u := by ext; simp
    rw [sum_boole,hu,G.card_neighborFinset_eq_degree,hr.degree_eq]
  simp_rw [he]
  rw [sum_comm]
  simp only [hc,sum_const,nsmul_eq_mul,G.card_neighborFinset_eq_degree,hr.degree_eq,sq]

lemma complement_card (hr : G.IsRegularOfDegree d) (a b : V) :
    ((G.neighborFinset a \ G.neighborFinset b).card : ℝ) = d - common G a b := by
  rw [common,eq_sub_iff_add_eq,← Nat.cast_add,card_sdiff_add_card_inter,
    G.card_neighborFinset_eq_degree,hr.degree_eq]

lemma deficitAt_nonneg (hr : G.IsRegularOfDegree d) (a : V) : 0 ≤ deficitAt G d a :=
  sum_nonneg fun b _ => mul_nonneg (common_nonneg G a b) (sub_nonneg.mpr (common_le G hr a b))

lemma deficit_nonneg (hr : G.IsRegularOfDegree d) : 0 ≤ deficit G d :=
  sum_nonneg fun a _ => deficitAt_nonneg G hr a

lemma triangles_nonneg : 0 ≤ triangles G :=
  sum_nonneg fun a _ => sum_nonneg fun u _ => common_nonneg G a u

omit [DecidableEq V] [Fintype V] in
lemma sigma_flip (u v a b : V) :
    sigma G u v a - sigma G u v b = sigma G a b u - sigma G a b v := by
  simp only [sigma,G.adj_comm u a,G.adj_comm u b,G.adj_comm v a,G.adj_comm v b]
  ring

omit [DecidableEq V] [Fintype V] in
lemma sigma_bound (u v a b : V) :
    |sigma G u v a - sigma G u v b| ≤ 2 ∧
      |sigma G u v a - sigma G u v b| ≤ (sigma G u v a - sigma G u v b)^2 := by
  unfold sigma
  split_ifs <;> norm_num

#print axioms common_row
#print axioms deficit_nonneg
end KiwiLean.R552.Switch
