import KiwiLean.R412.PathMetric

/-!
# R412: the metric of a realized list and the small-ball test

The metric at a level only sees the preceding centres. The Bellman
paths used by the implemented scan give exactly the sum of these
distances; no abstract shortest-path oracle remains.
-/

set_option autoImplicit false
open Finset
noncomputable section

namespace KiwiLean.R412.Adaptive

variable {V : Type*} {m N : ℕ} {d : Coordinates V m} {vertices : List V} {y : Point m}

theorem bundle_cost (y : Point m) (p : ℕ → List (Fin m)) (j : ℕ) :
    cost y (bundle p j).flatten = ∑ k ∈ range (j+1), cost y (p k) := by
  unfold bundle
  generalize j+1 = n
  induction n with
  | zero => simp [cost]
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.flatten_append,sum_range_succ,← ih]
    simp [cost]

structure PathData (d : Coordinates V m) (vertices : List V) (N : ℕ) (y : Point m) : Prop where
  complete : ∀ a, a ∈ vertices
  positive : d.Positive N y
  symmetric_base : ∀ h ≤ N, ∀ u v, y (d.base h u v) = y (d.base h v u)
  symmetric_extra : ∀ h ≤ N, ∀ i < h, ∀ c u v, y (d.extra h i c u v) = y (d.extra h i c v u)

namespace PathData

def edges (d : Coordinates V m) (c : ℕ → V) (h : ℕ) (u v : V) :=
  d.base h u v :: (List.range h).map fun i => d.extra h i (c i) u v

variable (H : PathData d vertices N y)

include H in
def network (c : ℕ → V) (h : ℕ) (hh : h ≤ N) : Network V m where
  links := edges d c h
  direct := d.base h
  vertices := vertices
  y := y
  hd _ _ := List.mem_cons_self ..
  hv := H.complete
  nn := by
    intro u v i hi
    rcases List.mem_cons.mp hi with rfl|hi
    · exact H.positive.1 h hh _ _
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
      exact H.positive.2 h hh j (List.mem_range.mp hj) _ _ _
  rev := by
    intro u v i hi
    rcases List.mem_cons.mp hi with rfl|hi
    · exact ⟨_,List.mem_cons_self ..,H.symmetric_base h hh v u⟩
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
      exact ⟨_,List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j,hj,rfl⟩),
        H.symmetric_extra h hh j (List.mem_range.mp hj) (c j) v u⟩

variable [Fintype V] [DecidableEq V]

@[instance_reducible] def path (c : ℕ → V) (h : ℕ) : PseudoMetricSpace V :=
  (H.network c (min h N) (min_le_right ..)).metric

theorem path_eq (c : ℕ → V) {h : ℕ} (hh : h ≤ N) (u v : V) :
    pdist (H.path c h) u v =
      ((cost y (Bellman.shortest (edges d c h) (d.base h) y vertices u v) : ℚ) : ℝ) := by
  change ((cost y (Bellman.shortest (edges d c (min h N)) (d.base (min h N)) y vertices u v) : ℚ) : ℝ) = _
  rw [min_eq_left hh]

theorem path_prefix {c e : ℕ → V} {h : ℕ} (hh : h ≤ N) (hp : ∀ i < h, c i = e i) (u v : V) :
    pdist (H.path c h) u v = pdist (H.path e h) u v := by
  have he : edges d c h = edges d e h := by
    funext a b
    unfold edges
    congr 1
    exact List.map_congr_left fun i hi => by rw [hp i (List.mem_range.mp hi)]
  rw [H.path_eq _ hh,H.path_eq _ hh,he]

theorem path_base (c : ℕ → V) {h : ℕ} (hh : h ≤ N) (u v : V) :
    pdist (H.path c h) u v ≤ (y (d.base h u v):ℝ) := by
  rw [H.path_eq _ hh]
  exact (H.network c h hh).metric_le (List.mem_cons_self ..)

theorem path_extra (c : ℕ → V) {i h : ℕ} (hh : h ≤ N) (hi : i < h) (u v : V) :
    pdist (H.path c h) u v ≤ (y (d.extra h i (c i) u v):ℝ) := by
  rw [H.path_eq _ hh]
  exact (H.network c h hh).metric_le
    (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩))

theorem tested_sum {q : Probe V N} (h : d.passes q y) :
    (y (d.targetIndex q):ℝ) ≤
      (∑ i ∈ range (q.level.val+1), pdist (H.path q.centres i) q.start (q.centres i)) + 1/8 := by
  have ht := h (d.paths vertices q y)
    (fun _ hh => (Coordinates.paths_spec H.complete H.positive hh).1)
  rw [bundle_cost] at ht
  have he : (∑ i ∈ range (q.level.val+1), pdist (H.path q.centres i) q.start (q.centres i)) =
      ((∑ i ∈ range (q.level.val+1), cost y (d.paths vertices q y i)):ℚ) := by
    rw [Rat.cast_sum]
    exact sum_congr rfl fun i hi => H.path_eq _ ((Nat.le_of_lt_succ (mem_range.mp hi)).trans
      (Nat.le_of_lt_succ q.level.isLt)) _ _
  rw [he]
  have ht' := (Rat.cast_le (K := ℝ)).mpr ht
  push_cast at ht' ⊢
  exact ht'

theorem small_test {q : Probe V N} (h : d.passes q y) {α : ℝ}
    (hslack : 1/8 + (q.level.val+1:ℝ)*α < 1/4)
    (hd : ∀ i ≤ q.level.val, pdist (H.path q.centres i) q.start (q.centres i) < α) :
    (y (d.targetIndex q):ℝ) < 1/4 := by
  have hh := sum_le_sum (s := range (q.level.val+1))
    (fun i hi => (hd i (Nat.le_of_lt_succ (mem_range.mp hi))).le)
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_succ] at hh
  linarith [H.tested_sum h]

end PathData

end KiwiLean.R412.Adaptive
