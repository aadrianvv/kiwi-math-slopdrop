import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Group.Fin.Basic

/-! MO 445777, the edited class H. Vertex labels are residues modulo 11.
The witness is the complement of the Andrásfai graph with gaps 1 mod 3. -/
namespace KiwiLean.Wave46_1
open Finset SimpleGraph
abbrev V := Fin 11

private abbrev edge (x y : V) := x ≠ y ∧ (y-x).val % 3 ≠ 1

def graph : SimpleGraph V where
  Adj := edge
  symm := by
    exact ⟨by decide +kernel⟩
  loopless := ⟨fun x h => h.1 rfl⟩

instance : DecidableRel graph.Adj := fun x y => inferInstanceAs (Decidable (x ≠ y ∧ (y-x).val % 3 ≠ 1))

-- One row per possible nonempty independent trace at vertex zero. Color one
-- realizes the trace; zero occurs only at the distinguished vertex.
private def rows : Array (Array (Fin 6)) :=
  #[#[0,1,1,2,2,3,3,4,4,5,5],
    #[0,2,2,1,1,3,3,4,4,5,5],
    #[0,2,2,3,1,1,4,3,5,5,4],
    #[0,2,2,3,3,4,1,5,5,4,1],
    #[0,2,2,3,3,4,4,1,1,5,5],
    #[0,2,2,3,3,4,4,5,5,1,1],
    #[0,2,1,1,3,2,4,4,3,5,5],
    #[0,2,1,3,3,2,1,4,4,5,5],
    #[0,2,1,3,3,2,4,5,5,1,4],
    #[0,2,2,3,3,1,1,4,4,5,5],
    #[0,2,2,3,3,1,4,5,5,1,4],
    #[0,2,2,3,4,4,5,3,1,1,5]]

private def color (i : Fin 12) (x : V) := rows[i.val]![x.val]!
private theorem proper : ∀ i x y, graph.Adj x y → color i x ≠ color i y := by decide +kernel
private theorem isolated : ∀ i x, color i x = color i 0 → x = 0 := by decide +kernel

private def Independent (S : Finset V) := ∀ x ∈ S, ∀ y ∈ S, ¬ graph.Adj x y
private instance (S : Finset V) : Decidable (Independent S) := by unfold Independent; infer_instance

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem local_trace : ∀ S : Finset V, (∀ x ∈ S, graph.Adj 0 x) →
    S.Nonempty → Independent S → ∃ i : Fin 12, ∀ x : V,
    x ∈ S ↔ graph.Adj 0 x ∧ color i x = 1 := by decide +kernel

private theorem shift : ∀ v x y : V, graph.Adj (x-v) (y-v) ↔ graph.Adj x y := by decide +kernel

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem chromatic_six : graph.chromaticNumber = 6 := by
  apply (SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable (n := 5)).mpr
  refine ⟨⟨Coloring.mk (color 0) (fun h => proper 0 _ _ h)⟩,?_⟩
  rintro ⟨c⟩
  have bound : ∀ S : Finset V, 2 < S.card → ¬ Independent S := by decide +kernel
  have h (i : Fin 5) : (univ.filter (fun x => c x = i)).card ≤ 2 := by
    apply Nat.le_of_not_gt
    intro ht
    apply bound _ ht
    intro x hx y hy hadj
    exact c.valid hadj ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  have hc := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset V)) (f := c)
    (t := (univ : Finset (Fin 5))) (fun _ _ => mem_univ _)
  have le := Finset.sum_le_sum (s := (univ : Finset (Fin 5))) (fun i _ => h i)
  simp at hc le
  omega

/-- A noncomplete graph in H: for each requested independent set, an optimal
coloring singles out v and has exactly that set as the neighborhood trace. -/
theorem noncomplete_class_H : graph ≠ ⊤ ∧ graph.chromaticNumber = 6 ∧
    ∀ (v : V) (S : Finset V), S.Nonempty → (∀ x ∈ S, graph.Adj v x) →
      (∀ x ∈ S, ∀ y ∈ S, ¬ graph.Adj x y) →
      ∃ (c : graph.Coloring (Fin 6)) (a : Fin 6),
        (∀ x, c x = c v → x = v) ∧ (∀ x, x ∈ S ↔ graph.Adj v x ∧ c x = a) := by
  refine ⟨?_,chromatic_six,?_⟩
  · intro h
    have e : (⊤ : SimpleGraph V).Adj 0 1 := by decide
    rw [← h] at e
    exact (by decide : ¬ graph.Adj 0 1) e
  intro v S hne hn hi
  let T := univ.filter (fun z : V => z+v ∈ S)
  have memT (z : V) : z ∈ T ↔ z+v ∈ S := by simp [T]
  have transAdj (x y : V) : graph.Adj x y ↔ graph.Adj (x+v) (y+v) := by
    simpa using shift v (x+v) (y+v)
  obtain ⟨s,hs⟩ := hne
  obtain ⟨i,ht⟩ := local_trace T (fun x hx => (transAdj 0 x).mpr
    (by simpa using hn _ ((memT x).mp hx))) ⟨s-v,(memT _).mpr (by simpa using hs)⟩
    (fun x hx y hy e => hi _ ((memT x).mp hx) _ ((memT y).mp hy) ((transAdj x y).mp e))
  refine ⟨Coloring.mk (fun x => color i (x-v)) (fun h => proper i _ _ ((shift v _ _).mpr h)),1,?_,?_⟩
  · intro x hx
    change color i (x-v) = color i (v-v) at hx
    exact sub_eq_zero.mp (isolated i (x-v) (by simpa using hx))
  · intro x
    change x ∈ S ↔ graph.Adj v x ∧ color i (x-v) = 1
    have := ht (x-v)
    rw [memT] at this
    simpa using this.trans (and_congr_left fun _ => by simpa using shift v v x)

#print axioms chromatic_six
#print axioms noncomplete_class_H
end KiwiLean.Wave46_1
