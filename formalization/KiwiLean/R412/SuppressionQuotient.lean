import KiwiLean.R412.ChartSuppression
import KiwiLean.R412.LocalDomination

/-!
# R412: the exact suppression set (6) on a quotient pseudometric

Only finitely enumerated valid routes are used to define the
suppression test. The minimizing comparison route is selected
from the actual chart family. Local domination is enough, and
the distinguished witness route never has to be a minimizer.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412
open Threshold Adaptive

variable {X B L E I : Type*} {D s lam b α K : ℝ} {n : E → ℕ}
  {A : Atlas X B L} [Fintype L] [DecidableEq L]

def Atlas.choices (A : Atlas X B L) (x y : X) :=
  (Route.candidates L).filter (A.path x y)

structure ChartTable (A : Atlas X B L) (C : ∀ e : E, Chain X (n e) D)
    (aux : X → Prop) (b : ℝ) where
  parts : X → X → Route L → Parts X E
  enough : ∀ x y, ∃ p, A.path x y p
  count : ∀ x y p, p ∈ A.choices x y → ((parts x y p).n:ℝ) ≤ b
  zeros : ∀ x y p, p ∈ A.choices x y → (parts x y p).sideZeros C
  endZeros : ∀ x y p, p ∈ A.choices x y → aux y → (parts x y p).auxiliaryZeros C
  starts : ∀ x y p, p ∈ A.choices x y → ∀ z q, q ∈ A.choices x z →
    (parts x y p).sharesStart C (parts x z q)

namespace ChartTable

variable {C : ∀ e : E, Chain X (n e) D} {aux : X → Prop} (R : ChartTable A C aux b)

def suppressed (lam : ℝ) (x : X) :=
  ∃ w, ∃ p ∈ A.choices x w, (R.parts x w p).blocked C (aux w) lam

def mask [Fintype X] (lam : ℝ) := univ.filter (R.suppressed lam)

def Records (H : LocalMetric A) (ds : E → PseudoMetricSpace X) (k : ℝ) :=
  ∀ x y p, p ∈ A.choices x y → H.chart.cost x y p = (R.parts x y p).cost ds / k

theorem quotient (M : E → Family I X) (hs : 0 ≤ s) (hl : 0 < lam)
    (hb : 1 ≤ b) (hk : 0 < K) (hscale : lam = α/(100000*b))
    (hsg : ∀ e, (C e).Signs) (hp : ∀ e, (C e).Payable (M e) K)
    {d : X → X → ℝ} (hd : MetricRows d) (H J : LocalMetric A) (hr : H.LocalRows d)
    (hrH : R.Records H (fun e => (C e).metric) 1)
    (hrJ : R.Records J (fun e => (C e).eta (M e) hs hl (zero_lt_one.trans_le hb) K) b) :
    ∃ π : PseudoMetricSpace X,
      (∀ x y, ∃ p ∈ A.choices x y, pdist π x y = J.chart.cost x y p) ∧
      (∀ x y p, A.path x y p → pdist π x y ≤ J.chart.cost x y p) ∧
      ∀ x, R.suppressed lam x → ∀ y, α/2 ≤ d x y → 4*clockV s lam b ≤ pdist π x y := by
  obtain ⟨π,best,h,_,he⟩ := chart_min_pseudometric (fun _ : Unit => J) R.enough
  have hu (x y : X) (p : Route L) (hpath : A.path x y p) :
      pdist π x y ≤ J.chart.cost x y p :=
    he x y _ (Itinerary.of_path hpath) _ (fun _ => le_rfl)
  have hc (x y : X) : best x y ∈ A.choices x y :=
    mem_filter.mpr ⟨(h x y).1,(h x y).2.1⟩
  have eq (x y : X) : pdist π x y = J.chart.cost x y (best x y) :=
    le_antisymm (hu x y _ (h x y).2.1) ((h x y).2.2.2 ())
  refine ⟨π,fun x y => ⟨_,hc x y,eq x y⟩,hu,?_⟩
  rintro x ⟨w,p,hp',hsmall⟩ y hy
  have hh := hy.trans (hr.domination hd x y _ (h x y).2.1)
  rw [hrH x y _ (hc x y),div_one] at hh
  rw [eq x y,hrJ x y _ (hc x y)]
  exact hsmall.separate (R.endZeros _ _ _ hp') (R.zeros _ _ _ hp')
    (R.starts _ _ _ hp' _ _ (hc x y)) M hs hl hb hk hscale (R.count _ _ _ (hc x y)) hsg hp hh

end ChartTable
end KiwiLean.R412
