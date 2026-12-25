import KiwiLean.R404.RingReplicaSmoothWindow
/-! # Exact conformal-radius convergence, on the full real cofinal mesh
The normalized target radii tend to the original chart-core radius, not just
to an unspecified comparable scale along selected subsequences. -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel
open Set Filter Metric Complex KiwiLean.R404.Triangular
open scoped Topology
def replicaBoard {V:Set Site} (D:DiskMap V) (t c:ℝ):Set Site :=
  physicalBlowup c (D.map '' closedBall 0 t)
theorem replica_scale_converges {V:Set Site} (D:DiskMap V) (dom:Domain V) {t:ℝ} (tp:0<t) (small:t<1) :
    Tendsto (fun c:ℝ=>radius (replicaBoard D t c)/(c*radius V)) atTop (𝓝 t) :=by
  apply tendsto_order.2;constructor
  · intro l lt
    filter_upwards [smooth_replicas_window D dom tp small le_rfl,eventually_ge_atTop (1:ℝ)] with c h big
    have cp:0<c:=by linarith only [big]
    apply lt_of_lt_of_le lt
    apply (le_div_iff₀ (mul_pos cp D.pos)).mpr
    simpa only [replicaBoard,mul_left_comm] using h.2.2.2.1
  · intro v tv
    let u:=min ((t+v)/2) ((t+1)/2)
    have tu:t<u:=lt_min (by linarith) (by linarith)
    have u1:u≤1:=(min_le_right ..).trans (by linarith)
    have uv:u<v:=lt_of_le_of_lt (min_le_left ..) (by linarith)
    filter_upwards [smooth_replicas_window D dom tp tu u1,eventually_ge_atTop (1:ℝ)] with c h big
    have cp:0<c:=by linarith only [big]
    apply lt_of_le_of_lt _ uv
    apply (div_le_iff₀ (mul_pos cp D.pos)).mpr
    simpa only [replicaBoard,mul_left_comm] using h.2.2.2.2
#print axioms replica_scale_converges
end KiwiLean.R398.Arm.Transform.Stop.Peel
