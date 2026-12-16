import KiwiLean.R552.QuadraticGraphToggle
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! Exact conversion between ordered dart sums and ordinary edge sums. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R552
open Finset
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem sum_dart_ends (F : V → V → ℝ) :
    (∑ e : G.Dart, F e.fst e.snd) = ∑ a, ∑ b ∈ G.neighborFinset a, F a b := by
  classical
  rw [← sum_fiberwise_of_maps_to (g := fun e : G.Dart => e.fst)
    (t := (univ : Finset V)) (fun _ _ => mem_univ _) _]
  apply sum_congr rfl
  intro a _
  rw [G.dart_fst_fiber a, sum_image (G.dartOfNeighborSet_injective a).injOn]
  simp only [SimpleGraph.dartOfNeighborSet]
  change (∑ b : G.neighborSet a, F a b) = _
  exact (sum_subtype (p := fun b => G.Adj a b) (G.neighborFinset a)
    (fun b => G.mem_neighborFinset a b) (F a)).symm

theorem sum_dart_edge_twice (F : Sym2 V → ℝ) :
    (∑ e : G.Dart, F e.edge) = 2*∑ e ∈ G.edgeFinset, F e := by
  classical
  rw [← sum_fiberwise_of_maps_to (g := SimpleGraph.Dart.edge)
    (t := G.edgeFinset) (fun d _ => G.mem_edgeFinset.mpr d.edge_mem) _]
  rw [mul_sum]
  apply sum_congr rfl
  intro e he
  have H : (∑ d ∈ (univ : Finset G.Dart).filter (fun d => d.edge = e), F d.edge) =
      ∑ _d ∈ (univ : Finset G.Dart).filter (fun d => d.edge = e), F e := by
    exact sum_congr rfl fun d hd => congrArg F (mem_filter.mp hd).2
  rw [H,sum_const,G.dart_edge_fiber_card e (G.mem_edgeFinset.mp he)]
  simp

omit [Fintype V] [DecidableRel G.Adj] in
theorem dart_toggleWeight (σ : V → ℝ) (e : G.Dart) :
    toggleEdgeWeight σ e.edge = σ e.fst + σ e.snd := by
  unfold toggleEdgeWeight
  change (∑ a ∈ s(e.fst,e.snd).toFinset, σ a) = _
  simp [Sym2.toFinset_mk_eq,e.adj.ne]

#print axioms sum_dart_ends
#print axioms sum_dart_edge_twice

end KiwiLean.R552
