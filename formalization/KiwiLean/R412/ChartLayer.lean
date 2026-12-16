import KiwiLean.R412.SuppressionQuotient
import KiwiLean.R412.ClockParameters

/-!
# R412: the quotient clock on one scale of a feasible LP array

The two nets use the actual support-restricted label family. The
directional table records their costs in the same chart positions
as the LP variables, with division by b. The two derived properties
are the implication in (L11) and the unit jump on paired edges.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Bump
open Adaptive Threshold Parameters

variable {X I B L E : Type*} [Fintype L] [DecidableEq L]

structure ChartLayer (A : Atlas X B L) (n : E → ℕ) (D b K : ℝ) (aux : X → Prop)
    (S : E → Finset X) (W : Family I X) (s : ℝ) (M : ℕ) (d : X → X → ℝ) where
  chain : ∀ e : E, Chain X (n e) D
  table : ChartTable A chain aux b
  raw : LocalMetric A
  normalized : LocalMetric A
  hb : 1 ≤ b
  hk : 0 < K
  hs : 0 < s
  hl : 0 < lam M b
  signs : ∀ e, (chain e).Signs
  pay : ∀ e, (chain e).Payable (W.onSupport (S e)) K
  localRows : raw.LocalRows d
  raw_cost : table.Records raw (fun e => (chain e).metric) 1
  norm_cost : table.Records normalized (fun e =>
    (chain e).eta (W.onSupport (S e)) hs.le hl (zero_lt_one.trans_le hb) K) b

namespace ChartLayer

variable {A : Atlas X B L} {n : E → ℕ} {D b K : ℝ} {aux : X → Prop}
  {S : E → Finset X} {W : Family I X} {s : ℝ} {M : ℕ} {d : X → X → ℝ}
  (V : ChartLayer A n D b K aux S W s M d)

structure Controls (π : PseudoMetricSpace X) : Prop where
  attains : ∀ x y, ∃ p ∈ A.choices x y, pdist π x y = V.normalized.chart.cost x y p
  minimal : ∀ x y p, A.path x y p → pdist π x y ≤ V.normalized.chart.cost x y p
  separates : ∀ x, V.table.suppressed (lam M b) x →
    ∀ y, alpha M/2 ≤ d x y → 4*width M b s ≤ pdist π x y

theorem controls (hd : MetricRows d) : ∃ π, V.Controls π := by
  obtain ⟨π,ha,hm,hc⟩ := V.table.quotient (fun e => W.onSupport (S e)) V.hs.le V.hl
    V.hb V.hk (α := alpha M) rfl V.signs V.pay hd V.raw V.normalized V.localRows
    V.raw_cost V.norm_cost
  exact ⟨π,ha,hm,hc⟩

def Paired (x y : X) :=
  ∃ p ∈ A.choices x y, let Q := V.table.parts x y p;
    ∀ i : Fin Q.n, let C := V.chain (Q.edge i);
      |C.ρ (Q.src i)-C.ρ (Q.dst i)| ≤ D ∧
        ∀ j, |C.raw.value j (Q.src i)-C.raw.value j (Q.dst i)| ≤ 1/s

variable {V} {π : PseudoMetricSpace X} {x y : X} {Δ : ℝ}

theorem Controls.edge (H : V.Controls π) (he : V.Paired x y) (hΔ : 1 ≤ Δ)
    (hn : ∀ e, 1000000*Δ ≤ (V.chain e).raw.norm) : pdist π x y ≤ 1 := by
  obtain ⟨p,hp,ht⟩ := he
  let Q := V.table.parts x y p
  have hb' := zero_lt_one.trans_le V.hb
  apply (H.minimal x y p (mem_filter.mp hp).2).trans
  rw [V.norm_cost _ _ _ hp]
  apply (div_le_one hb').mpr
  calc
    _ ≤ ∑ _i : Fin Q.n, (1:ℝ) := by
      exact sum_le_sum (fun i _ => (V.chain (Q.edge i)).eta_step
        (W.onSupport (S (Q.edge i))) V.hs V.hl hb' K hΔ (hn _) (ht i).1 (ht i).2)
    _ = (Q.n:ℝ) := by simp
    _ ≤ b := V.table.count x y p hp

end ChartLayer
end KiwiLean.R412.Bump
