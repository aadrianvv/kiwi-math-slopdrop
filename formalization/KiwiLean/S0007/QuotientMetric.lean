import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! Project a connected graph onto any partition and span the projected
graph by a tree. A geodesic in the tree lifts with one additive allowance
per distinct fiber on the path (never per crossing or per original vertex). -/
open Finset
namespace KiwiLean.S0007
noncomputable section
variable {V Q : Type*}

theorem connected_project (G : SimpleGraph V) (hc : G.Connected) (f : V → Q)
    (hf : Function.Surjective f) : (G.map f).Connected := by
  let : Nonempty Q := hc.nonempty.map f
  refine ⟨?_⟩
  intro u w
  obtain ⟨x,rfl⟩ := hf u
  obtain ⟨y,rfl⟩ := hf w
  have hr := (G.reachable_iff_reflTransGen x y).mp (hc x y)
  induction hr with
  | refl => exact SimpleGraph.Reachable.rfl
  | @tail a b _ e ih =>
    by_cases h : f a=f b
    · exact h ▸ ih
    · exact ih.trans (SimpleGraph.map_adj_apply' e h).reachable

/-- Fiber diameter may be measured in the original graph; it is not
necessary to provide a tree spanning each fiber, or any particular
lifting edges. -/
theorem lift_quotient_walk (G : SimpleGraph V) (hc : G.Connected) (f : V → Q)
    (b : Q → ℕ) (hb : ∀ i j, f i=f j → G.dist i j≤b (f i))
    {u w : Q} (p : (G.map f).Walk u w) (i j : V) (hi : f i=u) (hj : f j=w) :
    G.dist i j ≤ p.length + (p.support.map b).sum := by
  induction p generalizing i with
  | nil => simpa [hi] using hb i j (hi.trans hj.symm)
  | @cons u v w e p ih =>
    obtain ⟨x,y,hxy,hx,hy⟩ := ((SimpleGraph.map_adj' f G u v).1 e).2
    have d₁ := hb i x (hi.trans hx.symm)
    have d₂ := ih y hy hj
    have t₁ := hc.dist_triangle (u:=i) (v:=x) (w:=j)
    have t₂ := hc.dist_triangle (u:=x) (v:=y) (w:=j)
    rw [SimpleGraph.dist_eq_one_iff_adj.2 hxy] at t₂
    simp only [SimpleGraph.Walk.length_cons,SimpleGraph.Walk.support_cons,List.map_cons,List.sum_cons]
    rw [hi] at d₁
    omega

/-- Existence of an actual quotient tree valid simultaneously for all
original vertex pairs, with additive error bounded by the total of
the original fiber diameters. -/
theorem quotient_spanning_tree [Fintype Q] (G : SimpleGraph V) (hc : G.Connected) (f : V → Q)
    (hf : Function.Surjective f) (b : Q → ℕ) (hb : ∀ i j, f i=f j → G.dist i j≤b (f i)) :
    ∃ T : SimpleGraph Q, T≤G.map f ∧ T.IsTree ∧
      ∀ i j, G.dist i j ≤ T.dist (f i) (f j) + ∑ q,b q := by
  classical
  obtain ⟨T,hta,ht⟩ := (connected_project G hc f hf).exists_isTree_le
  refine ⟨T,hta,ht,fun i j ↦ ?_⟩
  obtain ⟨p,hp,hp'⟩ := ht.connected.exists_path_of_dist (f i) (f j)
  have hl := lift_quotient_walk G hc f b hb (p.mapLe hta) i j rfl rfl
  rw [SimpleGraph.Walk.length_mapLe,SimpleGraph.Walk.support_mapLe_eq_support,hp'] at hl
  have hsum : (p.support.map b).sum ≤ ∑ q,b q := by
    rw [← List.sum_toFinset _ hp.support_nodup]
    apply Finset.sum_le_univ_sum_of_nonneg
    intro; exact Nat.zero_le _
  exact hl.trans (Nat.add_le_add_left hsum _)

#print axioms quotient_spanning_tree
end
end KiwiLean.S0007
