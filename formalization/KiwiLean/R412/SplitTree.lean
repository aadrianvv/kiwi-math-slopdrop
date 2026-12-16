import KiwiLean.R412.LeafBalance

/-!
# R412 §6: tree metrics in edge-cut coordinates

Represent a weighted finite tree by the two sides of each edge.
The two endpoints differ at that edge only, and any two cuts are
compatible (one of the four intersections is empty). Zero edge
lengths are permitted. These elementary cut facts imply the four-point
inequality, so leaf balancing applies without a geometric oracle.
-/

set_option autoImplicit false
open Finset
noncomputable section

namespace KiwiLean.R412

variable {V E : Type*}

/-- A tree in its oriented edge-cut presentation. The connectivity
field is the assertion that every nontrivial vertex cut has an edge. -/
structure SplitTree (V E : Type*) where
  side : E → V → Bool
  u : E → V
  v : E → V
  cost : E → ℝ
  nn : ∀ e, 0 ≤ cost e
  start : ∀ e, side e (u e) = false
  finish : ∀ e, side e (v e) = true
  other : ∀ e f, f ≠ e → side f (u e) = side f (v e)
  compatible : ∀ e f, ∃ i j, ∀ x, side e x = i → side f x ≠ j
  connected : ∀ (P : V → Prop) (x y : V), P x → ¬ P y → ∃ e, P (u e) ≠ P (v e)

namespace SplitTree

private def bit (w : ℝ) (a b : Bool) : ℝ := if a = b then 0 else w

private theorem bit_tri {w : ℝ} (hw : 0 ≤ w) (a b c : Bool) :
    bit w a c ≤ bit w a b + bit w b c := by
  cases a <;> cases b <;> cases c <;> simp [bit] <;> linarith

private theorem pattern {w : ℝ} (hw : 0 ≤ w) {a b c d : Bool}
    (h : bit w a c + bit w b d < bit w a b + bit w c d) :
    a = c ∧ b = d ∧ a ≠ b := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp [bit] at h ⊢ <;> linarith

private theorem two_bits {a b : Bool} (h : a ≠ b) (c : Bool) : a = c ∨ b = c := by
  cases a <;> cases b <;> cases c <;> simp_all

variable (T : SplitTree V E)

def term (e : E) (x y : V) := bit (T.cost e) (T.side e x) (T.side e y)

theorem no_crossing {e f : E} {x y a b : V}
    (he : T.side e x = T.side e a ∧ T.side e y = T.side e b ∧ T.side e x ≠ T.side e y)
    (hf : T.side f x = T.side f b ∧ T.side f y = T.side f a ∧ T.side f x ≠ T.side f y) :
    False := by
  obtain ⟨i,j,h⟩ := T.compatible e f
  rcases two_bits he.2.2 i with hx|hy <;> rcases two_bits hf.2.2 j with ha|hb
  · exact h x hx ha
  · exact h a (he.1.symm.trans hx) (hf.2.1.symm.trans hb)
  · exact h b (he.2.1.symm.trans hy) (hf.1.symm.trans ha)
  · exact h y hy hb

variable [Fintype E]

@[instance_reducible] def metric : PseudoMetricSpace V where
  dist x y := ∑ e, T.term e x y
  dist_self x := by simp [term,bit]
  dist_comm x y := by
    refine sum_congr rfl ?_
    intro e _
    simp only [term,bit,eq_comm]
  dist_triangle x y z := by
    rw [← sum_add_distrib]
    exact sum_le_sum fun e _ => bit_tri (T.nn e) _ _ _

theorem dist_eq (x y : V) : pdist T.metric x y = ∑ e, T.term e x y := rfl

/-- If one coordinate rules out the first pairing, compatibility
forces the second pairing to work on every coordinate. -/
theorem four_point : FourPoint T.metric := by
  intro x y a b
  simp only [dist_eq,← sum_add_distrib]
  by_cases h : ∀ e, T.term e x y + T.term e a b ≤ T.term e x a + T.term e y b
  · exact le_max_of_le_left (sum_le_sum fun e _ => h e)
  push Not at h
  obtain ⟨e,he⟩ := h
  apply le_max_of_le_right
  refine sum_le_sum ?_
  intro f _
  by_contra! hf
  have hh : T.term f b a = T.term f a b := by simp only [term,bit,eq_comm]
  rw [← hh] at hf
  exact T.no_crossing (e := e) (f := f) (x := x) (y := y) (a := a) (b := b)
    (pattern (T.nn e) he) (pattern (T.nn f) hf)

/-- Distances across one edge change by exactly its length. -/
theorem across (e : E) (x : V) :
    pdist T.metric (T.v e) x = pdist T.metric (T.u e) x +
      (if T.side e x then -T.cost e else T.cost e) := by
  classical
  rw [dist_eq,dist_eq,← sum_erase_add _ _ (mem_univ e),← sum_erase_add _ (fun f =>
    T.term f (T.u e) x) (mem_univ e)]
  have he : ∑ f ∈ univ.erase e, T.term f (T.v e) x =
      ∑ f ∈ univ.erase e, T.term f (T.u e) x := by
    refine sum_congr rfl ?_
    intro f hf
    unfold term
    rw [T.other e f (mem_erase.mp hf).1]
  rw [he,add_assoc]
  congr 1
  cases h : T.side e x <;> simp [term,bit,T.start,T.finish,h]

theorem edge_length (e : E) : pdist T.metric (T.u e) (T.v e) = T.cost e := by
  rw [pdist_sym,T.across,T.start,pdist_zero]
  simp

/-- An endpoint of a separating edge lies on the geodesic. -/
theorem between {e : E} {x y : V} (he : T.side e x ≠ T.side e y) :
    pdist T.metric (T.u e) x + pdist T.metric (T.u e) y = pdist T.metric x y := by
  rw [dist_eq,dist_eq,dist_eq,← sum_add_distrib]
  refine sum_congr rfl ?_
  intro f _
  have hmid : T.side f (T.u e) = T.side f x ∨ T.side f (T.u e) = T.side f y := by
    by_cases h : T.side f x ≠ T.side f y
    · exact (two_bits h (T.side f (T.u e))).imp Eq.symm Eq.symm
    have hh := not_not.mp h
    left
    by_contra hn
    by_cases hf : f = e
    · subst f
      exact he hh
    obtain ⟨i,j,hc⟩ := T.compatible e f
    rcases two_bits hn j with hu|hx
    · cases i with
      | false => exact hc _ (T.start e) hu
      | true => exact hc _ (T.finish e) ((T.other e f hf).symm.trans hu)
    · rcases two_bits he i with hx'|hy'
      · exact hc _ hx' hx
      · exact hc _ hy' (hh.symm.trans hx)
  rcases hmid with h|h <;> simp only [term,bit,h,eq_comm,ite_true,zero_add,add_zero]

end SplitTree

end KiwiLean.R412
