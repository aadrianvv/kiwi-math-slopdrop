import KiwiLean.R412.VertexRecovery

/-!
# R412: the junction tie rule

At an internal junction choose any incident edge. Two leaves on
opposite sides certify a maximizing pair through this very vertex.
This prevents a point from being assigned to a nonincident edge
across a run of zero lengths.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.SplitTree

variable {V K : Type*} {F : Type} [Fintype F] (Q : SplitTree V F)
  {v o : V} {s : F → ℝ} {e : F} {leaf : K → V}

theorem radii_at_vertex (ho : ∀ f, Q.side f o = false) (h : ∀ f, Q.directed s v f = 0)
    (leaf : K → V) (i : K) :
    pdist Q.metric v (leaf i) - Q.radii o leaf s i = Q.rootShift s v := by
  have hh : Q.outward s v (leaf i) = 0 := by
    refine sum_eq_zero fun f _ => ?_
    split
    · exact rfl
    · exact h f
  rw [Q.reroot ho,hh,mul_zero,zero_add]

theorem touch_choice [Fintype K] (ho : ∀ f, Q.side f o = false) (hl : Q.spans leaf)
    (h : ∀ f, Q.directed s v f = 0) (he : Q.touches e v) :
    ∃ a b t, Q.side e (leaf a) ≠ Q.side e (leaf b) ∧
      Balanced Q.metric leaf (Q.radii o leaf s) a b t (Q.onEdge e (Q.tip e v)) := by
  obtain ⟨a,ha⟩ := hl e false
  obtain ⟨b,hb⟩ := hl e true
  have hs : Q.side e (leaf a) ≠ Q.side e (leaf b) := by rw [ha,hb]; decide
  have hd : pdist Q.metric v (leaf a) + pdist Q.metric v (leaf b) =
      pdist Q.metric (leaf a) (leaf b) := by
    rcases he with rfl|rfl
    · exact Q.between hs
    rw [Q.across,Q.across,ha,hb]
    simp only [Bool.false_eq_true,ite_true,ite_false]
    linarith [Q.between hs]
  have hr := Q.radii_at_vertex ho h leaf
  have hu : ∀ i j, pairScore Q.metric leaf (Q.radii o leaf s) i j ≤
      pairScore Q.metric leaf (Q.radii o leaf s) a b := by
    intro i j
    have hh := pdist_tri Q.metric (leaf i) v (leaf j)
    rw [pdist_sym _ (leaf i) v] at hh
    unfold pairScore
    linarith [hr a,hr b,hr i,hr j]
  obtain ⟨t,p,hp⟩ := balance_of_max_pair Q.four_point hu
  have hh := hp.score
  unfold pairScore at hh
  have ht : t = Q.rootShift s v := by linarith [hr a,hr b]
  have hz : p v = 0 := by
    rw [hp.formula,hr a,hr b,ht,sub_self,max_self]
  have hsum : p (Q.u e) + p (Q.v e) = Q.cost e := by
    have hlo := hp.vector.lower (Q.u e) (Q.v e)
    have h₁ := hp.vector.upper (Q.u e) (Q.v e)
    have h₂ := hp.vector.upper (Q.v e) (Q.u e)
    rw [pdist_sym] at h₂
    rcases he with rfl|rfl <;> linarith [Q.edge_length e]
  have hw := Q.vertex_projection ho hl h ⟨a,b,t,hp⟩ e
  have hm := Q.on_edge_of_sum hp.vector hsum
  rw [hm,Q.project_onEdge] at hw
  rw [hw] at hm
  exact ⟨a,b,t,hs,hm ▸ hp⟩

end KiwiLean.R412.SplitTree
