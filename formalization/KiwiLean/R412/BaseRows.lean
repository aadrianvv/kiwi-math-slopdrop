import KiwiLean.R412.HostMass
import KiwiLean.R412.ProbeMetric

/-!
# R412: the simultaneous real constraints (L2) and (L4)

The base coordinates have no order condition: in the host problem
ordering is imposed only on an individual directional support.
The same indexed array serves the geometric witness and shortest
path tests. On rational arrays the metric conditions imply all the
properties needed by the Bellman table.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Adaptive
open Threshold

variable {X I : Type*} {G : SimpleGraph X} {N m : ℕ}

structure MetricRows (f : X → X → ℝ) : Prop where
  nn : ∀ a b, 0 ≤ f a b
  diag : ∀ a, f a a = 0
  sym : ∀ a b, f a b = f b a
  tri : ∀ a b c, f a c ≤ f a b + f b c

theorem metric_rows (D : PseudoMetricSpace X) : MetricRows (@dist X D.toDist) := by
  let _ := D
  exact ⟨fun _ _ => dist_nonneg,dist_self,dist_comm,dist_triangle⟩

namespace Coordinates

variable (d : Coordinates X m) (w : Fin m → ℝ)

def σ (h : ℕ) (x y : X) := w (d.base h x y)
def χ (h i : ℕ) (c x y : X) := w (d.extra h i c x y)

structure BaseRows (G : SimpleGraph X) (A : Family I X) (z : I → X)
    (N : ℕ) (s : ℕ → ℝ) (K : ℝ) : Prop where
  metric : ∀ h ≤ N, MetricRows (d.σ w h)
  extra_metric : ∀ h ≤ N, ∀ i < h, ∀ c, MetricRows (d.χ w h i c)
  edge : ∀ h ≤ N, ∀ x y, G.Adj x y → d.σ w h x y ≤ 1/s h
  cap : ∀ h ≤ N, ∀ x y, d.σ w h x y ≤ 1
  dominated : ∀ h ≤ N, ∀ i < h, ∀ c x y, d.χ w h i c x y ≤ d.σ w h x y
  pay : ∀ h ≤ N, DiameterRows A (d.σ w h) (4*K*s 0/s h)
  extra_pay : ∀ h ≤ N, ∀ i < h, ∀ c, DiameterRows A (d.χ w h i c) (4*K*s i/s h)
  volume : ∀ h ≤ N, ∀ x, ∑ i ∈ A.labels, A.mass i * (1-d.σ w h x (z i)) ≤ 10*K*s h

variable {d w} {A : Family I X} {z : I → X} {s : ℕ → ℝ} {K : ℝ}

theorem BaseRows.path_data {y : Point m} {v : List X}
    (H : d.BaseRows (fun i => (y i:ℝ)) G A z N s K) (hv : ∀ a, a ∈ v) :
    PathData d v N y := by
  refine ⟨hv,⟨fun h hh a b => ?_,fun h hh i hi c a b => ?_⟩,
    fun h hh a b => ?_,fun h hh i hi c a b => ?_⟩
  · exact Rat.cast_nonneg.mp ((H.metric h hh).nn a b)
  · exact Rat.cast_nonneg.mp ((H.extra_metric h hh i hi c).nn a b)
  · exact Rat.cast_injective (α := ℝ) ((H.metric h hh).sym a b)
  · exact Rat.cast_injective (α := ℝ) ((H.extra_metric h hh i hi c).sym a b)

theorem Witness.base_rows {Y E : Type*} [MetricSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] [Fintype X] [Fintype E] {F : Interpolation G Y}
    (H : d.Witness w s F.send N) (T : Host Y E)
    {b : ℝ} (he : (Fintype.card E:ℝ) ≤ b) (hb : 1 ≤ b) (hk : 0 < K)
    (hw : F.window A (K/(100*b))) (hs : ∀ h ≤ N, 1 ≤ s h)
    (hz : ∀ i ∈ A.labels, z i ∈ A.points i)
    (hc : ∀ i ∈ A.labels, Interpolation.Joined G (A.points i))
    (hn : (Fintype.card X:ℝ)^2 ≤ s 0) :
    d.BaseRows w G A z N s K := by
  have ha (h : ℕ) (hh : h ≤ N) : d.σ w h = F.sigma (s h) :=
    funext fun _ => funext fun _ => H.base_eq h hh _ _
  have hx (h : ℕ) (hh : h ≤ N) (i : ℕ) (hi : i < h) (c : X) :
      d.χ w h i c = F.chi (s h) (s i) c :=
    funext fun _ => funext fun _ => H.extra_eq h hh i hi c _ _
  constructor
  · intro h hh
    rw [ha h hh]
    exact metric_rows (F.baseMetric (H.scales h hh))
  · intro h hh i hi c
    rw [hx h hh i hi c]
    exact metric_rows (F.extraMetric (H.scales h hh) (s i) c)
  · intro h hh x y hadj
    rw [ha h hh]
    exact F.base_edge (H.scales h hh) hadj
  · intro h hh x y
    rw [ha h hh]
    exact min_le_left ..
  · intro h hh i hi c x y
    rw [ha h hh,hx h hh i hi c]
    exact (F.variable_bounds (H.scales h hh) (s i) c x y).2.1
  · intro h hh
    rw [ha h hh]
    exact F.sigma_rows hb hk hw (H.scales h hh) hc hn
  · intro h hh i hi c
    rw [hx h hh i hi c]
    exact F.chi_rows T he hb hk hw (H.scales h hh) (H.scales i (hi.le.trans hh)) hc c
  · intro h hh x
    rw [ha h hh]
    exact F.volume_rows T he hb hk hw (hs h hh) hz x

end Coordinates

end KiwiLean.R412.Adaptive
