import KiwiLean.R412.StarArrays
import KiwiLean.R412.SheetLayer

/-!
# R412: actual star plans realize every comparison chart

The middle word charges exactly one short block at each turn and
one full traversal of each strict interior long link. These costs
are the chart cost of a local star metric, simultaneously for
arbitrary raw and normalized directional input arrays.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.StarPlan
open Adaptive

variable {X B L E : Type*} [Fintype L] [DecidableEq L] {A : Atlas X B L} {k : ℝ}
  (P : StarPlan A E) (g : E → PseudoMetricSpace X) (hk : 0 < k)

theorem turn_cost {e f : L} (h : A.graph.next e f) :
    (P.array g hk).localMetric.chart.turn e f = (P.turn e f).cost g/k := by
  change pdist ((P.array g hk).home (A.graph.dst e)) (A.gate (A.rev e)) (A.gate f) = _
  rw [StarData.gate_dist (P.array g hk) (A.src_rev e) h.1.symm]
  exact P.short_cost g hk _ _ _

theorem middle_cost (e : L) (p : List L) (f : L) (h : Interior.legal A.graph.next e p f) :
    Interior.charge (P.array g hk).localMetric.chart.turn
      (P.array g hk).localMetric.chart.link e p f = (P.middle e p f).cost g/k := by
  induction p generalizing e with
  | nil => exact P.turn_cost g hk h
  | cons t p ih =>
    rw [Interior.charge,middle,ChartWord.append_cost,ChartWord.append_cost,add_div,add_div,
      P.turn_cost g hk h.1,ih t h.2]
    exact congrArg (fun z => (P.turn e t).cost g/k + z + (P.middle t p f).cost g/k)
      (P.link_cost g hk t)

theorem records (x y : X) (p : Route L) (hp : A.path x y p) :
    (P.array g hk).localMetric.chart.cost x y p = (P.parts x y p).cost g/k := by
  rw [parts,ChartWord.parts_cost]
  cases p with
  | stay => exact P.block_cost g hk _ _ _ _
  | single e => exact P.hop_cost g hk e x y
  | many e p f =>
    rw [ChartCost.cost,word,ChartWord.append_cost,ChartWord.append_cost,add_div,add_div,
      P.middle_cost g hk e p f hp.2.2]
    exact congrArg₂ (· + ·) (congrArg (· + _) (P.start_cost g hk e x)) (P.stop_cost g hk f y)

theorem realizes {I : Type*} {N : ℕ} {S : Sheet X I B L E N}
    (P : StarPlan S.atlas E) (he : S.parts = P.parts) : S.Realizes := by
  intro g _ k hk
  refine ⟨(P.array g hk).localMetric,fun x y p hp => ?_⟩
  rw [he]
  exact P.records g hk x y p (mem_filter.mp hp).2

end KiwiLean.R412.StarPlan
