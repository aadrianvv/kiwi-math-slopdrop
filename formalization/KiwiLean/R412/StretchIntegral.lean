import KiwiLean.R412.SpanningList
import KiwiLean.R412.JointGrid
import Mathlib.Data.Nat.Choose.Bounds

/-!
# R412: the integer tree factor in the forest matrix

The finite multiplicative-weights construction is indexed by n² trees.
The entropy term is at most four, even for the complete simple graph.
An integral, positive, polylogarithmic allowance suffices; no real weight
or rounded logarithm has to be provided with the scheme.
-/

set_option autoImplicit false
noncomputable section
namespace KiwiLean.R412
open Perturbation
universe u

theorem Routing.TreeList.enlarge {X I : Type*} [Fintype I] {G : SimpleGraph X}
    {F : I → SimpleGraph X} {W W' : ℝ} (H : Routing.TreeList G F W) (hw : W ≤ W') :
    Routing.TreeList G F W' :=
  ⟨H.tree,H.sub,fun x y h => (H.edges x y h).trans (mul_le_mul_of_nonneg_left hw
    (Nat.cast_nonneg _))⟩

namespace Stretch
open SimpleGraph Routing

def allowance (k p n : ℕ) := (4*k+4)*levels n^p

lemma allowance_pos {k p n : ℕ} (hn : 2 ≤ n) : 1 ≤ allowance k p n := by
  have hh : 0 < levels n := Nat.clog_pos (by decide) (by omega)
  change 0 < (4*k+4)*levels n^p
  positivity

lemma entropy_le {n m : ℕ} (hn : 2 ≤ n) (hm : 0 < m) (hu : m ≤ n^2) :
    2*(n:ℝ)*Real.log m/(n^2 : ℕ) ≤ 4 := by
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have he := Real.log_le_log (Nat.cast_pos.mpr hm) (show (m:ℝ) ≤ (n:ℝ)^2 by exact_mod_cast hu)
  rw [Real.log_pow,Nat.cast_ofNat] at he
  rw [Nat.cast_pow,div_le_iff₀ (by positivity)]
  have hh : Real.log m ≤ 2*n := by linarith [Real.log_le_sub_one_of_pos hp]
  exact (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2*(n:ℝ))).trans_eq (by ring)

lemma allowance_bound {n m k p : ℕ} (hn : 2 ≤ n) (hm : 0 < m) (hu : m ≤ n^2) :
    4*((k:ℝ)*(levels n:ℝ)^p) + 2*(n:ℝ)*Real.log m/(n^2 : ℕ) ≤ allowance k p n := by
  have hh : 1 ≤ (levels n:ℝ) := by
    exact_mod_cast (show 1 ≤ levels n from Nat.clog_pos (by decide) (by omega))
  unfold allowance
  push_cast
  have he := entropy_le hn hm hu
  rw [Nat.cast_pow] at he
  linarith [one_le_pow₀ (n := p) hh]

variable {X : Type u} [Fintype X] {G : SimpleGraph X}

lemma edge_nonempty (hg : G.Connected) (hn : 2 ≤ Fintype.card X) : Nonempty G.edgeSet := by
  obtain ⟨x,y,hne⟩ := Fintype.one_lt_card_iff.mp hn
  obtain ⟨p,_⟩ := hg.exists_walk_length_eq_dist x y
  cases p with
  | nil => exact (hne rfl).elim
  | cons h _ => exact ⟨⟨_,G.mem_edgeSet.mpr h⟩⟩

theorem integral_tree_list [Fintype G.edgeSet] (hg : G.Connected)
    (hn : 2 ≤ Fintype.card X) {k p : ℕ}
    (h : Average.{u} (Fintype.card X) (Fintype.card G.edgeSet)
      ((k:ℝ) * (levels (Fintype.card X):ℝ)^p)) :
    ∃ F : Fin (Fintype.card X^2) → SimpleGraph X,
      TreeList G F (allowance k p (Fintype.card X)) := by
  let _ := edge_nonempty hg hn
  have hm : Fintype.card G.edgeSet ≤ Fintype.card X^2 := by
    rw [G.card_edgeSet]
    exact G.card_edgeFinset_le_card_choose_two.trans (Nat.choose_le_pow _ _)
  obtain ⟨F,hF⟩ := finite_spanning_list hg (by positivity) h
  exact ⟨F,hF.enlarge (allowance_bound hn Fintype.card_pos hm)⟩

#print axioms allowance_pos
#print axioms integral_tree_list
end Stretch
end KiwiLean.R412
