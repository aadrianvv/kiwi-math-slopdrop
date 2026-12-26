import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Topology.MetricSpace.Pseudo.Basic
/-! Genuine connected-component grouping of an ordered k-tuple in the
near/far decomposition, with no division by multiplicities and no
separation assumption on chart labels. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Finset SimpleGraph

def proximity {X:Type*} [PseudoMetricSpace X] {k:ℕ} (x:Fin k→X) (D:ℝ) : SimpleGraph (Fin k) where
  Adj i j := i≠j ∧ dist (x i) (x j)≤D
  symm := ⟨fun i j h=>⟨h.1.symm,(dist_comm (x j) (x i)).trans_le h.2⟩⟩
  loopless := ⟨fun _ h=>h.1 rfl⟩

def componentRoot {k:ℕ} (G:SimpleGraph (Fin k)) (i:Fin k):Fin k :=
  Classical.choose ((G.connectedComponentMk i).nonempty_supp)

theorem root_component {k:ℕ} (G:SimpleGraph (Fin k)) (i:Fin k):
    G.connectedComponentMk (componentRoot G i)=G.connectedComponentMk i :=
  Classical.choose_spec ((G.connectedComponentMk i).nonempty_supp)

theorem root_iff_reachable {k:ℕ} (G:SimpleGraph (Fin k)) (i j:Fin k):
    componentRoot G i = componentRoot G j ↔ G.Reachable i j := by
  constructor
  · intro e
    apply ConnectedComponent.exact
    rw [←root_component G i,e,root_component]
  · intro h
    have e:=ConnectedComponent.sound h
    exact congrArg (fun c : G.ConnectedComponent => Classical.choose c.nonempty_supp) e

theorem walk_spatial_length {X:Type*} [PseudoMetricSpace X] {k:ℕ} {x:Fin k→X} {D:ℝ}
    {i j:Fin k} (p:(proximity x D).Walk i j):
    dist (x i) (x j) ≤ (p.length:ℝ)*D := by
  induction p with
  | nil=>simp
  | @cons i j l e p ih =>
    refine (dist_triangle (x i) (x j) (x l)).trans ((add_le_add e.2 ih).trans_eq ?_)
    rw [Walk.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]

theorem component_diameter {X:Type*} [PseudoMetricSpace X] {k:ℕ} (x:Fin k→X) {D:ℝ} (dn:0≤D)
    {i j:Fin k} (e:componentRoot (proximity x D) i=componentRoot (proximity x D) j):
    dist (x i) (x j) ≤ (k:ℝ)*D := by
  obtain ⟨p,hp⟩:=((root_iff_reachable _ _ _).mp e).exists_isPath
  have n:p.length≤k:=by simpa only [Fintype.card_fin] using hp.length_lt.le
  exact (walk_spatial_length p).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast n) dn)

theorem components_separated {X:Type*} [PseudoMetricSpace X] {k:ℕ} (x:Fin k→X) (D:ℝ)
    {i j:Fin k} (e:componentRoot (proximity x D) i≠componentRoot (proximity x D) j):
    D < dist (x i) (x j) := by
  apply lt_of_not_ge
  intro close
  have ne:i≠j:=fun eq=>e (congrArg _ eq)
  have a:(proximity x D).Adj i j:=⟨ne,close⟩
  exact e ((root_iff_reachable _ _ _).2 a.reachable)

theorem fewer_groups_of_near_pair {X:Type*} [PseudoMetricSpace X] {k:ℕ} (x:Fin k→X) (D:ℝ)
    {i j:Fin k}(ne:i≠j)(near:dist (x i) (x j)≤D):
    (univ.image (componentRoot (proximity x D))).card < k := by
  classical
  let G:=proximity x D
  have a:G.Adj i j:=⟨ne,near⟩
  have e:componentRoot G i=componentRoot G j:=(root_iff_reachable _ _ _).2 a.reachable
  have n:¬Set.InjOn (componentRoot G) (↑(univ:Finset (Fin k))):=fun h=>ne (h (mem_univ i) (mem_univ j) e)
  have hcard : (univ.image (componentRoot G)).card < (univ:Finset (Fin k)).card :=
    lt_of_le_of_ne card_image_le (mt Finset.card_image_iff.mp n)
  simpa only [Finset.card_univ,Fintype.card_fin,G] using hcard

#print axioms component_diameter
#print axioms components_separated
#print axioms fewer_groups_of_near_pair
end KiwiLean.S0003
