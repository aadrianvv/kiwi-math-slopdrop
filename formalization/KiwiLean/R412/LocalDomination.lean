import KiwiLean.R412.ChartParts
import KiwiLean.R412.BaseRows
import KiwiLean.R412.ChartMetric

/-!
# R412: the directional domination rows (5) reduce to single links

A reduced itinerary is a sum of within-cluster and adjacent-cluster
moves. Once the base triangle inequalities hold, imposing (5) on
precisely these moves implies it on every reduced path, with no
cutoff needed. For the witness only local geometric waypoints are
therefore required.
-/

set_option autoImplicit false
noncomputable section

namespace KiwiLean.R412.LocalMetric
open Adaptive

variable {X B L E : Type*} {A : Atlas X B L} {M : LocalMetric A} {d : X → X → ℝ}

structure LocalRows (M : LocalMetric A) (d : X → X → ℝ) : Prop where
  stay : ∀ x y, A.tag x = A.tag y → d x y ≤ pdist (M.home (A.tag x)) x y
  hop : ∀ x y e, A.path x y (.single e) → d x y ≤ M.hop e x y

theorem LocalRows.domination (H : M.LocalRows d) (hd : MetricRows d) (x y : X)
    (p : Route L) (hp : A.path x y p) : d x y ≤ M.chart.cost x y p := by
  have he {u v : X} {a : Unit → ℝ} (h : Itinerary (fun _ : Unit => M) u v a) :
      d u v ≤ a () := by
    induction h with
    | stay hu => exact H.stay _ _ hu
    | hop e hu => exact H.hop _ _ e hu
    | join _ _ ih ih' => exact (hd.tri _ _ _).trans (add_le_add ih ih')
  exact he (Itinerary.of_path hp)

theorem local_iff [Fintype L] [DecidableEq L] (hd : MetricRows d) :
    M.LocalRows d ↔ ∀ x y p, p ∈ Route.candidates L → A.path x y p →
      d x y ≤ M.chart.cost x y p := by
  refine ⟨fun h x y p _ => h.domination hd x y p,fun h => ⟨?_,?_⟩⟩
  · intro x y he
    exact h x y .stay ((Route.mem_candidates _).mpr (Nat.zero_le _)) he
  · intro x y e he
    exact h x y (.single e) ((Route.mem_candidates _).mpr (by simp [Route.length])) he

variable {Y : Type*} [MetricSpace Y] {D s : ℝ} {G : SimpleGraph X}

theorem geometric_domination (F : Interpolation G Y) (T : Host Y E)
    (C : E → ProjectionAxis X D) (hs : 0 < s)
    (hw : ∀ x y, A.tag x = A.tag y → ∃ P : Parts X E,
      P.Traces T C (F.send x) (F.send y) ∧
        P.cost (fun e => (C e).metric hs) = pdist (M.home (A.tag x)) x y)
    (hh : ∀ x y e, A.path x y (.single e) → ∃ P : Parts X E,
      P.Traces T C (F.send x) (F.send y) ∧
        P.cost (fun f => (C f).metric hs) = M.hop e x y)
    (x y : X) (p : Route L) (hp : A.path x y p) :
    F.sigma s x y ≤ M.chart.cost x y p := by
  have h : M.LocalRows (F.sigma s) := by
    constructor
    · intro u v huv
      obtain ⟨_,ht,he⟩ := hw u v huv
      exact (ht.dominate hs).trans_eq he
    · intro u v e huv
      obtain ⟨_,ht,he⟩ := hh u v e huv
      exact (ht.dominate hs).trans_eq he
  exact h.domination (metric_rows (F.baseMetric hs)) x y p hp

end KiwiLean.R412.LocalMetric
