import KiwiLean.R412.ChartWord

/-!
# R412: actual star arrays and oriented chart costs

Pull every edge metric back through its projection. The identical
near-side gate substitutions imply flatness for arbitrary input
metrics. Divide by the common chart normalization only once.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.StarPlan

variable {X B L E : Type*} {A : Atlas X B L} {k : ℝ} (P : StarPlan A E)
  (g : E → PseudoMetricSpace X) (hk : 0 < k)

@[instance_reducible] def coordinate (e : E) : PseudoMetricSpace X where
  dist x y := pdist (g e) (P.project e x) (P.project e y)/k
  dist_self _ := by rw [pdist_zero,zero_div]
  dist_comm x y := congrArg (· / k) (pdist_sym _ _ _)
  dist_triangle x y z := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (pdist_tri ..) hk.le

@[instance_reducible] def cluster (c : B) : PseudoMetricSpace X where
  dist x y := ∑ e ∈ P.short c, pdist (P.coordinate g hk e) x y
  dist_self _ := by simp
  dist_comm _ _ := sum_congr rfl fun _ _ => pdist_sym ..
  dist_triangle x y z := by
    rw [← sum_add_distrib]
    exact sum_le_sum (fun _ _ => pdist_tri ..)

def array : StarData A where
  short := P.cluster g hk
  edge e := P.coordinate g hk (P.long e)
  reverse e x y := by rw [P.reverse]
  flat e f h := by
    change pdist _ _ _ / k = _
    rw [P.flat e f h,pdist_zero,zero_div]

theorem leg_cost (e : E) (x y : X) :
    pdist (P.coordinate g hk e) x y = ChartWord.cost [P.leg e x y] g/k := by
  simp [ChartWord.cost,leg]
  rfl

theorem short_cost (c : B) (x y : X) :
    pdist ((P.array g hk).short c) x y = (P.shortWord c x y).cost g/k := by
  change (∑ e ∈ P.short c, pdist (g e) (P.project e x) (P.project e y)/k) = _
  rw [← sum_div]
  simp [shortWord,ChartWord.cost,List.map_map,sum_map_toList,Function.comp_def,leg]

theorem block_cost (c : B) (U : Finset L) (x y : X) :
    pdist ((P.array g hk).partialStar c U) x y = (P.block c U x y).cost g/k := by
  rw [StarData.partial_dist,P.short_cost,block,ChartWord.append_cost,add_div]
  congr 1
  change (∑ e ∈ U, pdist (g (P.long e))
    (P.project (P.long e) x) (P.project (P.long e) y)/k) = _
  rw [← sum_div]
  simp [ChartWord.cost,List.map_map,sum_map_toList,Function.comp_def,leg]

variable [Fintype L] [DecidableEq L]

theorem side_cost (e : L) (x y : X) :
    pdist ((P.array g hk).other e) x y = (P.side e x y).cost g/k :=
  P.block_cost g hk _ _ x y

theorem hop_cost (e : L) (x y : X) :
    (P.array g hk).hop e x y = (P.hop e x y).cost g/k := by
  rw [StarData.hop,StarData.tail,StarData.tail,P.side_cost,
    pdist_sym _ y (A.gate (A.rev e)),P.side_cost,hop,ChartWord.append_cost,ChartWord.append_cost,
    add_div,add_div]
  exact congrArg (fun t => (P.side e x (A.gate e)).cost g/k + t +
    (P.side (A.rev e) (A.head e) y).cost g/k) (P.leg_cost g hk (P.long e) _ _)

theorem start_cost (e : L) (x : X) :
    (P.array g hk).hop e x (A.head e) = (P.start e x).cost g/k := by
  have hh : (P.array g hk).tail (A.rev e) (A.head e) = 0 := pdist_zero _ _
  rw [StarData.hop,hh,add_zero,StarData.tail,P.side_cost,start,ChartWord.append_cost,add_div]
  exact congrArg (_ + ·) (P.leg_cost g hk (P.long e) _ _)

theorem stop_cost (e : L) (y : X) :
    (P.array g hk).hop e (A.gate e) y = ChartWord.cost (P.stop e y) g/k := by
  have hh : (P.array g hk).tail e (A.gate e) = 0 := pdist_zero _ _
  rw [StarData.hop,hh,zero_add,StarData.tail,pdist_sym _ y (A.gate (A.rev e)),P.side_cost,
    stop,ChartWord.append_cost,add_div]
  exact congrArg (· + _) (P.leg_cost g hk (P.long e) _ _)

theorem link_cost (e : L) :
    (P.array g hk).hop e (A.gate e) (A.head e) =
      ChartWord.cost [P.leg (P.long e) (A.gate e) (A.head e)] g/k := by
  have h₁ : (P.array g hk).tail e (A.gate e) = 0 := pdist_zero _ _
  have h₂ : (P.array g hk).tail (A.rev e) (A.head e) = 0 := pdist_zero _ _
  rw [StarData.hop,h₁,h₂,zero_add,add_zero]
  exact P.leg_cost g hk _ _ _

end KiwiLean.R412.StarPlan
