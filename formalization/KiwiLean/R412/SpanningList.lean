import KiwiLean.R412.DemandStretch

/-!
# R412: the complete LINE-POWER list reduction

Input: the classical unweighted average-stretch guarantee for connected
simple graphs of the indicated bounded sizes. Output: n² actual spanning
trees with a simultaneous edgewise guarantee for the original graph.
The average-stretch algorithm itself is an explicit external premise.
-/

set_option autoImplicit false
noncomputable section

namespace KiwiLean.R412.Stretch
open SimpleGraph Routing
universe u

/-- Uniform average stretch for unweighted instances of bounded size.
The edge enumeration has exactly one entry per undirected edge. -/
def Average (n m : ℕ) (B : ℝ) : Prop :=
  ∀ (V D : Type u) [Fintype V] [Fintype D] (P : SimpleGraph V) (E : Edges P D),
    P.Connected → Fintype.card V ≤ n+2*m → Fintype.card D ≤ 4*m →
    Function.Injective (fun j => s(E.src j,E.dst j)) →
    ∃ Q : SimpleGraph V, Q ≤ P ∧ Q.IsTree ∧
      (∑ j, (Q.dist (E.src j) (E.dst j) : ℝ)) ≤ Fintype.card D * B

variable {X J : Type u} {G : SimpleGraph X}

theorem edge_names (G : SimpleGraph X) : Nonempty (Edges G G.edgeSet) := by
  have he (e : G.edgeSet) : ∃ x y, s(x,y) = e.val := by
    rcases e with ⟨⟨x,y⟩,_⟩
    exact ⟨x,y,rfl⟩
  choose x y h using he
  refine ⟨⟨x,y,?_,?_⟩⟩
  · intro j
    apply (G.mem_edgeSet).mp
    rw [h]
    exact j.property
  intro u v huv
  exact ⟨⟨s(u,v),(G.mem_edgeSet).mpr huv⟩,Sym2.eq_iff.mp (h _)⟩

variable [Fintype X] {B : ℝ}

theorem Average.weighted [Fintype J] [Nonempty J] (hg : G.Connected)
    (E : Edges G J) (hB : 0 ≤ B)
    (h : Average.{u} (Fintype.card X) (Fintype.card J) B) :
    ∃ pick, Weighted E pick (2*B) := by
  have : Nonempty X := hg.nonempty
  have hp (w : J → ℕ) (hw : ∀ j, 0 < w j) :
      ∃ T : SimpleGraph X, T.IsTree ∧ T ≤ G ∧
        ∑ j, (w j:ℝ)*T.dist (E.src j) (E.dst j) ≤ (∑ j, (w j:ℝ))*(2*B) := by
    let M := expand E w
    have hc : Fintype.card (X ⊕ Fresh w) ≤ Fintype.card X + 2*Fintype.card J := by
      rw [Fintype.card_sum]
      exact Nat.add_le_add_left (fresh_bound hw) _
    obtain ⟨Q,hsub,hT,hs⟩ := h _ _ M.graph M.enumeration (expand_connected hg E w)
      hc (expanded_edges hw) M.once
    exact ⟨suppress Q,M.spanning_tree hsub hT,expand_sub E hsub,
      demand_estimate E hw hsub hT.connected hB hs⟩
  choose! pick hh using hp
  exact ⟨pick,by positivity,fun w hw => (hh w hw).1,
    fun w hw => (hh w hw).2.1,fun w hw => (hh w hw).2.2⟩

theorem finite_spanning_list [Fintype G.edgeSet] [Nonempty G.edgeSet]
    (hg : G.Connected) (hB : 0 ≤ B)
    (h : Average.{u} (Fintype.card X) (Fintype.card G.edgeSet) B) :
    let n := Fintype.card X
    let m := Fintype.card G.edgeSet
    ∃ F : Fin (n^2) → SimpleGraph X,
      TreeList G F (4*B + 2*(n:ℝ)*Real.log m/(n^2 : ℕ)) := by
  obtain ⟨E⟩ := edge_names G
  obtain ⟨pick,hw⟩ := h.weighted hg E hB
  have hh := (hw.quadratic hg).1
  rw [show 2*(2*B) = 4*B by ring] at hh
  exact ⟨_,hh⟩

end KiwiLean.R412.Stretch
