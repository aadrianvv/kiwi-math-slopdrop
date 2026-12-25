import KiwiLean.R007.OrdinaryTwoStageLimit
import Mathlib.Topology.Order.LiminfLimsup
/-! Uniqueness of the joined two-area coefficient without selecting
a limiting path. Even on a nonnested mesh family, any realized
price that is eventually close to each sufficiently fine Gaussian
mesh must converge to the same canonical mesh liminf. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open Filter Real Set
open scoped Topology
theorem saddle_mesh_liminf (target mesh:ℕ→ℝ)
    (close:∀δ:ℝ,0<δ→∀ᶠ G in atTop,∀ᶠ n in atTop,|target n-mesh G|≤δ):
    Tendsto target atTop (𝓝 (liminf mesh atTop)) ∧ Tendsto mesh atTop (𝓝 (liminf mesh atTop)):=by
  obtain ⟨v,hv⟩:=Gaussian.limit_of_small_approximants target (fun G _=>mesh G) mesh
    (fun _=>tendsto_const_nhds) (fun d dp=>(close d dp).exists)
  have hm:Tendsto mesh atTop (𝓝 v):=by
    apply Metric.tendsto_nhds.mpr;intro ε ep
    filter_upwards [close (ε/3) (by positivity)] with G hG
    obtain ⟨n,A,B⟩:=(hG.and (Metric.tendsto_nhds.mp hv (ε/3) (by positivity))).exists
    have H:=dist_triangle (mesh G) (target n) v
    rw [dist_comm (mesh G) (target n),Real.dist_eq (target n) (mesh G)] at H
    linarith only[H,A,B,ep]
  rw[hm.liminf_eq];exact ⟨hv,hm⟩
#print axioms saddle_mesh_liminf
end KiwiLean.R007.BlockFourier.MacroBridge
