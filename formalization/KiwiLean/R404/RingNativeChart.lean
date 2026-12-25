import KiwiLean.R404.RingChartTiles
import KiwiLean.R404.PivotalLinear

/-! # Genuine disk-chart transport of the annular and painted sets

No crossing-law or invariance-principle hypothesis occurs here; the
disk maps are precisely the ones attached to the marked lattice
quadrilaterals. The first and last radii use the *actual* sets of
equilateral lattice sites and their closed tiles. -/

noncomputable section
namespace KiwiLean.R404.Triangular.PivotalAngle
open Set Metric KiwiLean.R404.RingTransfer KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Cardy KiwiLean.R398.Arm.Transform.Stop.Peel
variable {V : Set Site}

theorem native_chart_tiles (D : DiskMap V) (G : PlanarGauge) {s : ℝ}
    (size : G.K < s) (small : G.K*(s+G.K) < radius V/1024) :
    ({w : ℂ | ‖w‖ ≤ 1 ∧ G.value w < (s-G.K)/radius V-
      gaugeError G 2097152 (radius V) (s-G.K)} ⊆ D.project '' tileRegion (captured G s)) ∧
    (D.project '' tileRegion (captured G s) ⊆
      {w : ℂ | G.value w ≤ (s+G.K)/radius V+gaugeError G 2097152 (radius V) (s+G.K)}) := by
  exact chart_tiles G D.project D.map D.pos size (by norm_num) small D.zero
    (by simpa only [closure_ball (0:ℂ) one_ne_zero] using D.regular.2) D.left
    (fun z hz => project_error D hz)

theorem native_paint (D : DiskMap V) {n : ℕ} (size : 3 < (n:ℝ))
    (small : 3*((n:ℝ)+3) < radius V/1024) :
    ({w : ℂ | ‖w‖ ≤ 1 ∧ axialValue w < ((n:ℝ)-3)/radius V-
      gaugeError paintGauge 2097152 (radius V) ((n:ℝ)-3)} ⊆ D.project '' tileRegion (boxAround 0 n)) ∧
    (D.project '' tileRegion (boxAround 0 n) ⊆
      {w : ℂ | axialValue w ≤ ((n:ℝ)+3)/radius V+
        gaugeError paintGauge 2097152 (radius V) ((n:ℝ)+3)}) := by
  simpa only [captured_paint,show paintGauge.K = (3:ℝ) from rfl,show paintGauge.value = axialValue from rfl] using native_chart_tiles D paintGauge size small

theorem native_disk (D : DiskMap V) {s : ℝ} (size : 1 < s)
    (small : s+1 < radius V/1024) :
    ({w : ℂ | ‖w‖ ≤ 1 ∧ ‖w‖ < (s-1)/radius V-
      gaugeError diskGauge 2097152 (radius V) (s-1)} ⊆ D.project '' tileRegion (disk s)) ∧
    (D.project '' tileRegion (disk s) ⊆
      {w : ℂ | ‖w‖ ≤ (s+1)/radius V+gaugeError diskGauge 2097152 (radius V) (s+1)}) := by
  simpa only [captured_disk,show diskGauge.K = (1:ℝ) from rfl,show diskGauge.value = (‖·‖) from rfl] using native_chart_tiles D diskGauge size (by simpa only [show diskGauge.K = (1:ℝ) from rfl,one_mul] using small)

#print axioms native_chart_tiles
#print axioms native_paint
#print axioms native_disk
end KiwiLean.R404.Triangular.PivotalAngle

