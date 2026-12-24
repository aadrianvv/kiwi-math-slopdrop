module

public import KiwiLean.S0696.Stellar
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Combinatorics.SimpleGraph.Matching

@[expose] public section

namespace KiwiLean.S0696

open scoped Classical

noncomputable section

variable {α : Type*} [Fintype α]

lemma exists_hamiltonianCycle_stellar_none (G : SimpleGraph α) {u v x y : α}
    (huv : G.Adj u v) (hx : G.Adj u x ∧ G.Adj v x) (hy : G.Adj u y ∧ G.Adj v y)
    (hxy : x ≠ y) (hxyadj : ¬G.Adj x y)
    (hcommon : ∀ w, G.Adj u w → G.Adj v w → w = x ∨ w = y) :
    ∃ (a : (stellarGraph G u v).neighborSet none)
      (p : (neighborLink (stellarGraph G u v) none).Walk a a),
      p.IsHamiltonianCycle ∧ (neighborLink (stellarGraph G u v) none).IsCycles := by
  let H := stellarGraph G u v
  let L := neighborLink H none
  let U : H.neighborSet none := ⟨some u, Or.inl rfl⟩
  let X : H.neighborSet none := ⟨some x, Or.inr (Or.inr ⟨hx.1, hx.2⟩)⟩
  let V : H.neighborSet none := ⟨some v, Or.inr (Or.inl rfl)⟩
  let Y : H.neighborSet none := ⟨some y, Or.inr (Or.inr ⟨hy.1, hy.2⟩)⟩
  have hUXne : U ≠ X := by
    intro h
    exact hx.1.ne (Option.some.inj (congrArg Subtype.val h))
  have hUVne : U ≠ V := by
    intro h
    exact huv.ne (Option.some.inj (congrArg Subtype.val h))
  have hUYne : U ≠ Y := by
    intro h
    exact hy.1.ne (Option.some.inj (congrArg Subtype.val h))
  have hXVne : X ≠ V := by
    intro h
    exact hx.2.ne' (Option.some.inj (congrArg Subtype.val h))
  have hXYne : X ≠ Y := by
    intro h
    exact hxy (Option.some.inj (congrArg Subtype.val h))
  have hVYne : V ≠ Y := by
    intro h
    exact hy.2.ne (Option.some.inj (congrArg Subtype.val h))
  have hUX : L.Adj U X := by
    change H.Adj (some u) (some x)
    rw [show H = stellarGraph G u v from rfl, stellarAdj_some_some]
    refine ⟨hx.1, ?_⟩
    simp [hx.2.ne', huv.ne, hx.1.ne']
  have hXV : L.Adj X V := by
    change H.Adj (some x) (some v)
    rw [show H = stellarGraph G u v from rfl, stellarAdj_some_some]
    refine ⟨hx.2.symm, ?_⟩
    simp [hx.1.ne', hx.2.ne', huv.ne']
  have hVY : L.Adj V Y := by
    change H.Adj (some v) (some y)
    rw [show H = stellarGraph G u v from rfl, stellarAdj_some_some]
    refine ⟨hy.2, ?_⟩
    simp [huv.ne', hy.2.ne', hy.1.ne']
  have hYU : L.Adj Y U := by
    change H.Adj (some y) (some u)
    rw [show H = stellarGraph G u v from rfl, stellarAdj_some_some]
    refine ⟨hy.1.symm, ?_⟩
    simp [hy.1.ne', hy.2.ne', huv.ne]
  let q : L.Walk X U := .cons hXV (.cons hVY (.cons hYU .nil))
  let p : L.Walk U U := .cons hUX q
  have hqpath : q.IsPath := by
    apply SimpleGraph.Walk.IsPath.mk'
    simp [q, hXVne, hXYne, hUXne.symm, hVYne, hUVne.symm, hUYne.symm]
  have hsnd : p.snd = X := by simp [p]
  have hpcycle : p.IsCycle := by
    rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
    constructor
    · rw [show p.tail = q.copy hsnd.symm rfl by
        simp [p, SimpleGraph.Walk.tail_cons]]
      exact (SimpleGraph.Walk.isPath_copy q hsnd.symm rfl).mpr hqpath
    · simp [p, q]
  have hcard : Fintype.card (H.neighborSet none) = 4 := by
    change Fintype.card {x // H.Adj none x} = 4
    rw [Fintype.card_of_subtype (H.neighborFinset none) (H.mem_neighborFinset none)]
    exact degree_stellar_none G huv hx hy hxy hcommon
  have hUV : ¬L.Adj U V := by
    change ¬H.Adj (some u) (some v)
    rw [show H = stellarGraph G u v from rfl, stellarAdj_some_some]
    simp
  have hVU : ¬L.Adj V U := fun h => hUV h.symm
  have hXY : ¬L.Adj X Y := by
    change ¬H.Adj (some x) (some y)
    rw [show H = stellarGraph G u v from rfl, stellarAdj_some_some]
    exact fun h => hxyadj h.1
  have hYX : ¬L.Adj Y X := fun h => hXY h.symm
  have ha' (a : H.neighborSet none) : a = U ∨ a = X ∨ a = V ∨ a = Y := by
    have ha : a.val ∈ H.neighborFinset none := by
      rw [H.mem_neighborFinset]
      exact a.property
    change a.val ∈ (stellarGraph G u v).neighborFinset none at ha
    rw [neighborFinset_stellar_none G hx hy hcommon] at ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with h | h | h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Or.inr (Or.inl (Subtype.ext h)))
    · exact Or.inr (Or.inl (Subtype.ext h))
    · exact Or.inr (Or.inr (Or.inr (Subtype.ext h)))
  have hU : L.neighborSet U = {X, Y} := by
    ext a
    have ha := ha' a
    change L.Adj U a ↔ a = X ∨ a = Y
    rcases ha with rfl | rfl | rfl | rfl
    · simp [hUXne, hUYne]
    · simp [hUX, hXYne]
    · simp [hUV, hXVne.symm, hVYne]
    · simp [hYU.symm, hXYne.symm]
  have hX : L.neighborSet X = {U, V} := by
    ext a
    have ha := ha' a
    change L.Adj X a ↔ a = U ∨ a = V
    rcases ha with rfl | rfl | rfl | rfl
    · simp [hUX.symm, hUVne]
    · simp [hUXne.symm, hXVne]
    · simp [hXV, hUVne.symm]
    · simp [hXY, hUYne.symm, hVYne.symm]
  have hV : L.neighborSet V = {X, Y} := by
    ext a
    have ha := ha' a
    change L.Adj V a ↔ a = X ∨ a = Y
    rcases ha with rfl | rfl | rfl | rfl
    · simp [hVU, hUXne, hUYne]
    · simp [hXV.symm, hXYne]
    · simp [hXVne.symm, hVYne]
    · simp [hVY, hXYne.symm]
  have hY : L.neighborSet Y = {U, V} := by
    ext a
    have ha := ha' a
    change L.Adj Y a ↔ a = U ∨ a = V
    rcases ha with rfl | rfl | rfl | rfl
    · simp [hYU, hUVne]
    · simp [hYX, hUXne.symm, hXVne]
    · simp [hVY.symm, hUVne.symm]
    · simp [hUYne.symm, hVYne.symm]
  refine ⟨U, p, ?_, ?_⟩
  · refine SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨hpcycle, ?_⟩
    have hplen : p.length = 4 := by simp [p, q]
    exact hplen.trans hcard.symm
  · intro a _
    rcases ha' a with rfl | rfl | rfl | rfl
    · rw [hU]
      exact Set.ncard_pair hXYne
    · rw [hX]
      exact Set.ncard_pair hUVne
    · rw [hV]
      exact Set.ncard_pair hXYne
    · rw [hY]
      exact Set.ncard_pair hUVne

omit [Fintype α] in
lemma exists_hamiltonianCycle_of_preconnected_isCycles {G : SimpleGraph α} [Finite α]
    (hG : G.Preconnected) (hcyc : G.IsCycles) {v : α} (hv : (G.neighborSet v).Nonempty) :
    ∃ p : G.Walk v v, p.IsHamiltonianCycle := by
  let c := G.connectedComponentMk v
  have hsupp : c.supp = Set.univ := by
    apply Set.eq_univ_of_forall
    intro w
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
    exact @Subsingleton.elim G.ConnectedComponent hG.subsingleton_connectedComponent _ _
  obtain ⟨p, hp, hverts⟩ :=
    hcyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
      (c := c) SimpleGraph.ConnectedComponent.connectedComponentMk_mem hv
  refine ⟨p, SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support.mpr ⟨hp, ?_⟩⟩
  intro w
  rw [← SimpleGraph.Walk.mem_verts_toSubgraph, hverts, hsupp]
  exact Set.mem_univ w

end

end KiwiLean.S0696
