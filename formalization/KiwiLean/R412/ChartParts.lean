import KiwiLean.R412.DirectionalClock

/-!
# R412: certifying the directional sum on a chart

The finite array retains multiplicities, so two copies of one base
edge may be charged independently. A certificate consists only of
waypoints in the original host. Each step is stationary or follows
a single edge between the indicated projected positions. Capping
and scaling preserve domination of the base distance.
-/

set_option autoImplicit false
open Finset
noncomputable section

namespace KiwiLean.R412

structure Parts (X E : Type*) where
  n : ℕ
  edge : Fin n → E
  src : Fin n → X
  dst : Fin n → X

namespace Parts
open Adaptive

variable {X E Y : Type*} {D s : ℝ} (P : Parts X E)

def cost (m : E → PseudoMetricSpace X) :=
  ∑ i, pdist (m (P.edge i)) (P.src i) (P.dst i)

theorem one_le_cost (m : E → PseudoMetricSpace X) (i : Fin P.n) :
    pdist (m (P.edge i)) (P.src i) (P.dst i) ≤ P.cost m :=
  single_le_sum (f := fun j => pdist (m (P.edge j)) (P.src j) (P.dst j))
    (fun _ _ => pdist_nn ..) (mem_univ i)

variable [MetricSpace Y]

def Traces (T : Host Y E) (A : E → ProjectionAxis X D) (u v : Y) : Prop :=
  ∃ q : ℕ → Y, q 0 = u ∧ q P.n = v ∧
    ∀ i : Fin P.n, q i = q (i.val+1) ∨
      (q i = T.atPos (P.edge i) ((A (P.edge i)).t (P.src i)) ∧
        q (i.val+1) = T.atPos (P.edge i) ((A (P.edge i)).t (P.dst i)))

private theorem scaled_path (hs : 0 < s) (q : ℕ → Y) (n : ℕ) :
    scaled s (dist (q 0) (q n)) ≤ ∑ i ∈ range n, scaled s (dist (q i) (q (i+1))) := by
  induction n with
  | zero => simp [scaled]
  | succ n ih =>
    rw [sum_range_succ]
    exact (scaled_triangle hs dist_nonneg dist_nonneg (dist_triangle (q 0) (q n) _)).trans
      (add_le_add ih le_rfl)

variable {P}

theorem Traces.dominate {T : Host Y E} {A : E → ProjectionAxis X D} {u v : Y}
    (h : P.Traces T A u v) (hs : 0 < s) :
    scaled s (dist u v) ≤ P.cost (fun e => (A e).metric hs) := by
  obtain ⟨q,rfl,rfl,hq⟩ := h
  have he := scaled_path hs q P.n
  rw [← Fin.sum_univ_eq_sum_range] at he
  refine he.trans (sum_le_sum fun i _ => ?_)
  rcases hq i with hi|⟨hi,hj⟩
  · rw [hi,dist_self]
    simp [scaled]
  rw [hi,hj]
  have hl := lipschitzWith_iff_dist_le_mul.mp (T.lip (P.edge i))
    ((A (P.edge i)).t (P.src i)) ((A (P.edge i)).t (P.dst i))
  rw [NNReal.coe_one,one_mul,Real.dist_eq] at hl
  exact min_le_min le_rfl (div_le_div_of_nonneg_right hl hs.le)

end Parts
end KiwiLean.R412
