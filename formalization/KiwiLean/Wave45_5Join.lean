module

public import KiwiLean.Wave45_5Core
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

@[expose] public section
namespace KiwiLean.Wave45_5

open SimpleGraph
open scoped Sym2
variable {V : Type*} (G : SimpleGraph V)

/-- Choose a vertex of each component. All these vertices will be identified. -/
noncomputable def componentRoot (c : G.ConnectedComponent) : V := c.exists_rep.choose

theorem root_component (c : G.ConnectedComponent) :
    G.connectedComponentMk (componentRoot G c) = c := c.exists_rep.choose_spec

abbrev JoinedVertex := Option {x : V // x ≠ componentRoot G (G.connectedComponentMk x)}

noncomputable def joinMap (x : V) : JoinedVertex G := by
  classical
  exact if h : x = componentRoot G (G.connectedComponentMk x) then none else some ⟨x,h⟩

noncomputable def joinedGraph : SimpleGraph (JoinedVertex G) := G.map (joinMap G)

theorem same_component_inj {x y : V} (hc : G.connectedComponentMk x = G.connectedComponentMk y)
    (h : joinMap G x = joinMap G y) : x=y := by
  classical
  unfold joinMap at h
  split at h <;> split at h
  · grind
  · contradiction
  · contradiction
  · simpa using h

private theorem nonroot_inj {x y : V} (hn : joinMap G x ≠ none) (h : joinMap G x = joinMap G y) : x=y := by
  classical
  unfold joinMap at hn h
  split at h
  · rename_i hx
    exact False.elim (hn (dite_eq_left hx))
  · split at h
    · contradiction
    · simpa using h

noncomputable def joinHom : G →g joinedGraph G :=
  SimpleGraph.Hom.map _ _ (fun h eq => h.ne (same_component_inj G
    (ConnectedComponent.connectedComponentMk_eq_of_adj h) eq))

private theorem join_root (c : G.ConnectedComponent) : joinMap G (componentRoot G c) = none := by
  classical
  simp [joinMap,root_component]

theorem joined_connected [Nonempty V] : (joinedGraph G).Connected := by
  classical
  have path (x : V) : (joinedGraph G).Reachable (joinMap G x) none := by
    have hp : G.Reachable x (componentRoot G (G.connectedComponentMk x)) :=
      ConnectedComponent.exact (root_component G _).symm
    have h := hp.map (joinHom G)
    change (joinedGraph G).Reachable (joinMap G x) (joinMap G (componentRoot G _)) at h
    simpa only [join_root] using h
  have allpath (w : JoinedVertex G) : (joinedGraph G).Reachable w none := by
    cases w with
    | none => exact .refl _
    | some w => simpa [joinMap,w.property] using path w.val
  exact ⟨fun x y => (allpath x).trans (allpath y).symm⟩

private theorem join_ordered_inj {a b c d : V} (hab : G.Adj a b) (hcd : G.Adj c d)
    (ha : joinMap G a = joinMap G c) (hb : joinMap G b = joinMap G d) : a=c ∧ b=d := by
  have hc₁ := ConnectedComponent.connectedComponentMk_eq_of_adj hab
  have hc₂ := ConnectedComponent.connectedComponentMk_eq_of_adj hcd
  by_cases hr : joinMap G a = none
  · have hn : joinMap G b ≠ none := fun h => hab.ne (same_component_inj G hc₁ (hr.trans h.symm))
    have h := nonroot_inj G hn hb
    exact ⟨same_component_inj G (by rw [hc₁,h,hc₂]) ha,h⟩
  · have h := nonroot_inj G hr ha
    exact ⟨h,same_component_inj G (by rw [← hc₁,h,hc₂]) hb⟩

private theorem joinEdges_inj : Set.InjOn (Sym2.map (joinMap G)) G.edgeSet := by
  intro e he d hd eq
  induction e using Sym2.ind with | _ a b =>
    induction d using Sym2.ind with | _ c d =>
      rcases Sym2.eq_iff.mp eq with ⟨ha,hb⟩ | ⟨ha,hb⟩
      · exact Sym2.eq_iff.mpr (.inl (join_ordered_inj G he hd ha hb))
      · exact Sym2.eq_iff.mpr (.inr (join_ordered_inj G he (show G.Adj d c from (show G.Adj c d from hd).symm) ha hb))

variable [Fintype V] [DecidableRel G.Adj]
noncomputable instance joinedFintype : Fintype (JoinedVertex G) := Fintype.ofFinite _
noncomputable instance joinedDec : DecidableRel (joinedGraph G).Adj := Classical.decRel _

theorem joined_edge_image [DecidableEq (JoinedVertex G)] : (joinedGraph G).edgeFinset = G.edgeFinset.image (Sym2.map (joinMap G)) := by
  classical
  ext e
  induction e using Sym2.ind with | _ a b =>
    constructor
    · intro he
      obtain ⟨_,u,v,hu,rfl,rfl⟩ := (SimpleGraph.map_adj' _ _ _ _).mp (SimpleGraph.mem_edgeFinset.mp he)
      exact Finset.mem_image.mpr ⟨s(u,v),SimpleGraph.mem_edgeFinset.mpr hu,rfl⟩
    · intro he
      obtain ⟨e,he,heq⟩ := Finset.mem_image.mp he
      rw [← heq]
      induction e using Sym2.ind with | _ x y =>
        exact SimpleGraph.mem_edgeFinset.mpr ((joinHom G).map_adj (SimpleGraph.mem_edgeFinset.mp he))

theorem joined_count : (joinedGraph G).edgeFinset.card = G.edgeFinset.card := by
  classical
  rw [joined_edge_image,Finset.card_image_of_injOn]
  simpa using joinEdges_inj G

theorem degree_le_join (x : V) : G.degree x ≤ (joinedGraph G).degree (joinMap G x) := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree,← SimpleGraph.card_neighborFinset_eq_degree]
  apply Finset.card_le_card_of_injOn (joinMap G)
  · intro y hy
    exact ((joinedGraph G).mem_neighborFinset _ _).mpr ((joinHom G).map_adj ((G.mem_neighborFinset _ _).mp hy))
  · intro a ha b hb eq
    exact same_component_inj G
      ((ConnectedComponent.connectedComponentMk_eq_of_adj ((G.mem_neighborFinset _ _).mp ha)).symm.trans
       (ConnectedComponent.connectedComponentMk_eq_of_adj ((G.mem_neighborFinset _ _).mp hb))) eq

theorem specialty_le_join : specialty G ≤ specialty (joinedGraph G) := by
  classical
  unfold specialty
  rw [joined_edge_image,Finset.sum_image]
  · apply Finset.sum_le_sum
    intro e _
    induction e using Sym2.ind with | _ x y =>
      exact min_le_min (degree_le_join G x) (degree_le_join G y)
  · simpa using joinEdges_inj G

#print axioms joined_connected
#print axioms joined_count
#print axioms specialty_le_join
end KiwiLean.Wave45_5
