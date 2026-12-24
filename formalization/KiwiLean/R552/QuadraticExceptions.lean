import KiwiLean.R552.QuadraticDarts

/-! Edges excluded by the reserve can contribute only through a triangle. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R552
open Finset
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Fintype V] in
theorem incident_toggle_weight {u v z : V} (huv : G.Adj u v) (huz : G.Adj u z) :
    (toggleEdgeWeight (Switch.sigma G u v) s(u,z))^2 = if G.Adj v z then 1 else 0 := by
  have H (j : V) : ¬G.Adj j j := G.irrefl
  by_cases h : G.Adj v z <;>
    norm_num only [toggleEdgeWeight,Sym2.toFinset_mk_eq,
      sum_insert (notMem_singleton.mpr huz.ne),sum_singleton,Switch.sigma,huv.symm,huz,H,h,
      ite_true,ite_false]

theorem sum_incidence_toggle {u v : V} (huv : G.Adj u v) :
    ∑ e ∈ G.incidenceFinset u, (toggleEdgeWeight (Switch.sigma G u v) e)^2 =
      Switch.common G u v := by
  classical
  let f (z : V) := if G.Adj v z then (1:ℝ) else 0
  let g (e : Sym2 V) := (toggleEdgeWeight (Switch.sigma G u v) e)^2
  have H : (∑ e : G.incidenceSet u, g e.1) = ∑ z : G.neighborSet u, f z.1 := by
    refine Fintype.sum_equiv (G.incidenceSetEquivNeighborSet u).symm _ _ ?_ |>.symm
    intro z
    change f z.1 = g s(u,z.1)
    exact (incident_toggle_weight G huv z.2).symm
  have Hl : (∑ e ∈ G.incidenceFinset u, g e) = ∑ e : G.incidenceSet u, g e.1 :=
    sum_subtype (p := fun e => e ∈ G.incidenceSet u) _ (fun e => G.mem_incidenceFinset) g
  have Hr : (∑ z ∈ G.neighborFinset u, f z) = ∑ z : G.neighborSet u, f z.1 :=
    sum_subtype (p := fun z => G.Adj u z) _ (fun z => G.mem_neighborFinset u z) f
  change _ = _ at H
  rw [← Hl,← Hr] at H
  rw [H]
  unfold f Switch.common
  rw [sum_boole]
  congr 2
  ext a
  simp

theorem full_toggle_sum_le {u v : V} (huv : G.Adj u v) :
    (∑ e ∈ G.edgeFinset, (toggleEdgeWeight (Switch.sigma G u v) e)^2) ≤
      matchingToggleWeight G {u,v} (Switch.sigma G u v) + 2 * Switch.common G u v := by
  classical
  let g (e : Sym2 V) := (toggleEdgeWeight (Switch.sigma G u v) e)^2
  let A := eligibleToggleEdges G {u,v}
  have hsub : A ⊆ G.edgeFinset := filter_subset _ _
  have hx : G.edgeFinset \ A ⊆ G.incidenceFinset u ∪ G.incidenceFinset v := by
    intro e he
    have hE := (mem_sdiff.mp he).1
    have hN := (mem_sdiff.mp he).2
    have hD : ¬Disjoint ({u,v} : Finset V) e.toFinset :=
      fun h => hN (mem_filter.mpr ⟨hE,h⟩)
    have hN' : u ∈ e ∨ v ∈ e := by
      classical
      by_contra hn
      push Not at hn
      apply hD
      rw [disjoint_left]
      intro z hz hze
      rcases mem_insert.mp hz with rfl | hz
      · exact hn.1 (Sym2.mem_toFinset.mp hze)
      · rw [mem_singleton.mp hz] at hze
        exact hn.2 (Sym2.mem_toFinset.mp hze)
    rcases hN' with hu | hv
    · exact mem_union.mpr (Or.inl (G.mem_incidenceFinset.mpr ⟨G.mem_edgeFinset.mp hE,hu⟩))
    · exact mem_union.mpr (Or.inr (G.mem_incidenceFinset.mpr ⟨G.mem_edgeFinset.mp hE,hv⟩))
  have hs : (∑ e ∈ G.edgeFinset \ A, g e) + (∑ e ∈ A, g e) = ∑ e ∈ G.edgeFinset, g e :=
    sum_sdiff hsub
  have hU : (∑ e ∈ G.incidenceFinset u ∪ G.incidenceFinset v, g e) ≤
      (∑ e ∈ G.incidenceFinset u, g e) + (∑ e ∈ G.incidenceFinset v, g e) := by
    have H := sum_union_inter (s₁ := G.incidenceFinset u) (s₂ := G.incidenceFinset v) (f := g)
    have hn : 0 ≤ ∑ e ∈ G.incidenceFinset u ∩ G.incidenceFinset v,g e :=
      sum_nonneg fun _ _ => sq_nonneg _
    linarith
  have hsum := (sum_le_sum_of_subset_of_nonneg hx (fun e _ _ => sq_nonneg _)).trans hU
  have hg : (∑ e ∈ G.incidenceFinset v, g e) = Switch.common G u v := by
    have H := sum_incidence_toggle G huv.symm
    have hσ : Switch.sigma G u v = fun z => -Switch.sigma G v u z := by
      funext a
      unfold Switch.sigma
      ring
    simp only [g,hσ,toggleEdgeWeight,sum_neg_distrib,neg_sq]
    simpa [toggleEdgeWeight, Switch.common_symm G u v] using H
  change (∑ e ∈ G.edgeFinset, g e) ≤ (∑ e ∈ A, g e)+_
  have hu : (∑ e ∈ G.incidenceFinset u, g e) = Switch.common G u v := sum_incidence_toggle G huv
  linarith [hu,hg]

#print axioms full_toggle_sum_le
end KiwiLean.R552
