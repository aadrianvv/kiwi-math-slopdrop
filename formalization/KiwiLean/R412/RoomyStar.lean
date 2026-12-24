import KiwiLean.R412.StarContinuity

/-!
# R412: the terminal separation needed for actual reconstruction

A multi-edge chart has a long terminal on each root path and
an internal root. A one-edge chart is different: its root is a
leaf. Directly compare the two diagonal pairs with the mixed
pair, using the two strict margins of the score.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.SplitTree

variable {V F K : Type*} [Fintype F] (Q : SplitTree V F)
  (o : V) (leaf : K → V) (z : F → ℝ)

def separatedDiagonal :=
  let r := Q.radii o leaf z
  ∀ i, ∃ j k, pairScore Q.metric leaf r i i < pairScore Q.metric leaf r j k

theorem deep {U : ℝ} (hz : ∀ f, |z f| ≤ U) (x : V) :
    |Q.rootScore z x| ≤ (Fintype.card F:ℝ)*U := by
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans (b := ∑ _ : F, U)
  · apply sum_le_sum
    intro f _
    split
    · exact hz _
    · exact (abs_zero (α := ℝ)).le.trans ((abs_nonneg _).trans (hz f))
  · simp

theorem roomy {U : ℝ} (ho : ∀ e, Q.side e o = false) (hs : Q.spans leaf)
    (hi : ∃ f, Q.u f = o) (hz : ∀ f, |z f| ≤ U)
    (ht : ∀ i, ∃ f, Q.v f = leaf i ∧ 4*((Fintype.card F:ℝ)*U) < Q.cost f) :
    Q.separatedDiagonal o leaf z := by
  obtain ⟨f,hf⟩ := hi
  obtain ⟨a,ha⟩ := hs f false
  obtain ⟨b,hb⟩ := hs f true
  have ha' (i : K) : 4*((Fintype.card F:ℝ)*U) < pdist Q.metric o (leaf i) := by
    obtain ⟨e,he,hc⟩ := ht i
    rw [← he,pdist_sym,Q.across e o,ho]
    simp only [Bool.false_eq_true,ite_false]
    exact hc.trans_le (le_add_of_nonneg_of_le (pdist_nn ..) le_rfl)
  have h := Q.between (e := f) (x := leaf a) (y := leaf b) (by rw [ha,hb]; decide)
  rw [hf] at h
  intro i
  refine ⟨a,b,?_⟩
  unfold pairScore radii
  rw [pdist_zero]
  linarith [(abs_le.mp (Q.deep z hz (leaf a))).1,(abs_le.mp (Q.deep z hz (leaf b))).1,
    (abs_le.mp (Q.deep z hz (leaf i))).2,ha' i]

theorem single_edge {e : F} (ho : Q.u e = o) (he : ∀ f, f = e) (hs : Q.spans leaf)
    (hl : ∀ i, leaf i = Q.u e ∨ leaf i = Q.v e)
    (hz : 0 < z e ∧ z e < Q.cost e) :
    Q.separatedDiagonal o leaf z := by
  obtain ⟨a,ha⟩ := hs e false
  obtain ⟨b,hb⟩ := hs e true
  have ha' := (hl a).resolve_right (fun h => by rw [h,Q.finish] at ha; contradiction)
  have hb' := (hl b).resolve_left (fun h => by rw [h,Q.start] at hb; contradiction)
  have hu (x : V) : Q.rootScore z x = if Q.side e x then z e else 0 := by
    unfold rootScore
    exact sum_eq_single_of_mem e (mem_univ _) (fun f _ hf => False.elim (hf (he f)))
  intro i
  refine ⟨a,b,?_⟩
  unfold pairScore radii
  rcases hl i with hi|hi <;>
    simp only [← ho,hi,ha',hb',pdist_zero,Q.edge_length,hu,Q.start,Q.finish,
      Bool.false_eq_true,ite_false,ite_true] <;> linarith

end KiwiLean.R412.SplitTree
