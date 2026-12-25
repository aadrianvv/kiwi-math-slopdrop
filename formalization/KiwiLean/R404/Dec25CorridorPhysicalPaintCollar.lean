import KiwiLean.R404.Dec25CorridorChartPadding
import KiwiLean.R404.Dec23GPSPhysicalQuadEncoding
import KiwiLean.R404.TriangularSpatialRounding
import KiwiLean.R404.TriangularEuclideanShortcut
import KiwiLean.R404.TriangularShortcutVoronoiNeighbor

/-! A moving marked paint square, including two extra lattice layers
and every point of each closed hexagonal tile, belongs wholly to one
side of each fixed test rectangle. The rounding and the physical
linear change of variables are accounted for. The padding may avoid
a prescribed countable set and is chosen before the paint radius. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Corridor
open Set Filter GPSQuad
open scoped Topology

theorem moving_mark {K R:ℕ→ℝ}{γ:ℝ}(kp:∀n,0<K n)(kl:Tendsto K atTop atTop)
    (rat:Tendsto (fun n=>K n/R n) atTop (𝓝 γ))(y:ℝ×ℝ):
    Tendsto (fun n=>scaledEquilateral (R n) (latticeFloorSite (K n) y))
      atTop (𝓝 (γ • equilateralCoordinates y)):=by
  refine (rat.smul ((tendsto_scaledEquilateral_floor y).comp kl)).congr fun n=>?_
  dsimp only [Function.comp_apply,scaledEquilateral]
  rw [smul_smul]
  congr 1
  field_simp [(kp n).ne']

private theorem collar_tile {R:ℝ}(rp:0<R){c z:Site}{x y:Plane}{ε δ:ℝ}
    (ep:0<ε)(dp:0<δ)(ds:δ<ε/8)(fine:R⁻¹<ε/20)
    (near:dist (scaledEquilateral R c) y<ε/4)(hz:z∈boxAround c (⌊δ*R⌋₊+2))
    (tilemem:x∈tile R z):dist x y<ε:=by
  have H:=Triangular.dist_to_equilateralVoronoi_center_le rp (x:=z) (u:=x) tilemem
  have F:(⌊δ*R⌋₊:ℝ)≤δ*R:=Nat.floor_le (mul_nonneg dp.le rp.le)
  have bd:latticeDist c z≤⌊δ*R⌋₊+2:=hz
  have L:(latticeDist c z:ℝ)≤δ*R+2:=(by exact_mod_cast bd : (latticeDist c z:ℝ)≤ (⌊δ*R⌋₊:ℝ)+2) |>.trans (by linarith)
  have E:dist (scaledEquilateral R z) (scaledEquilateral R c) ≤ 2*δ+4*R⁻¹:=by
    have H2:=(scaledEquilateral_latticeDist_comparison rp c z).2
    rw [dist_comm] at H2
    apply (mul_le_mul_iff_right₀ rp).mp
    have inv_cancel : R * R⁻¹ = 1 := mul_inv_cancel₀ rp.ne'
    nlinarith only [H2,L,inv_cancel]
  linarith only [dist_triangle x (scaledEquilateral R z) y,
    dist_triangle (scaledEquilateral R z) (scaledEquilateral R c) y,H,E,near,ds,fine,ep]

theorem padded_full_patches {ι κ:Type*} [Finite ι] [Finite κ]
    (Q:ι→Quad Plane)(den:ι→ℝ)(one:∀i,1≤den i)(y:κ→ℝ×ℝ)
    {K R:ℕ→ℝ}{γ:ℝ}(kp:∀n,0<K n)(rp:∀n,0<R n)
    (kl:Tendsto K atTop atTop)(rl:Tendsto R atTop atTop)
    (rat:Tendsto (fun n=>K n/R n) atTop (𝓝 γ))
    {t u:ℝ}(tp:0≤t)(tu:t<u)(u1:u≤1)(S:Set ℝ)(sc:S.Countable):
    ∃q∈Ioo t u,q∉S ∧ ∀ᶠ δ in 𝓝[>] (0:ℝ),∀ᶠ n in atTop,
      ∀i j z,z∈boxAround (latticeFloorSite (K n) (y j)) (⌊δ*R n⌋₊+2) →
      ∀x∈tile (R n) z, x∈rectangle (padded (Q i) (q/den i)) ↔
        γ • equilateralCoordinates (y j)∈rectangle (padded (Q i) (q/den i)):=by
  obtain ⟨q,hq,out,H⟩:=chart_family_collar Q den one (fun j=>γ • equilateralCoordinates (y j))
    tp tu u1 S sc
  refine ⟨q,hq,out,?_⟩
  let Test (v:ι×κ)(δ:ℝ)(n:ℕ):Prop :=
    ∀ z,z∈boxAround (latticeFloorSite (K n) (y v.2)) (⌊δ*R n⌋₊+2) →
    ∀ x∈tile (R n) z, x∈rectangle (padded (Q v.1) (q/den v.1)) ↔
      γ • equilateralCoordinates (y v.2)∈rectangle (padded (Q v.1) (q/den v.1))
  have tests (v:ι×κ):∀ᶠ δ in 𝓝[>] (0:ℝ),∀ᶠ n in atTop, Test v δ n:=by
    obtain ⟨ε,ep,cc⟩:=Metric.eventually_nhds_iff_ball.mp (H v.1 v.2)
    have small:(0:ℝ)<ε/8:=by positivity
    have inv:Tendsto (fun n=>(R n)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp rl
    have fine:=inv.eventually_lt_const (show (0:ℝ)<ε/20 by positivity)
    have close:=Metric.tendsto_nhds.mp (moving_mark kp kl rat (y v.2)) (ε/4) (by positivity)
    filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds small).filter_mono nhdsWithin_le_nhds] with δ dp ds
    filter_upwards [fine,close] with n fn cn
    intro z hz x hx
    exact cc _ (collar_tile (rp n) ep dp ds fn cn hz hx)
  filter_upwards [Filter.eventually_all.mpr tests] with δ a
  filter_upwards [Filter.eventually_all.mpr a] with n b
  intro i j
  exact b (i,j)

#print axioms moving_mark
#print axioms padded_full_patches
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Corridor
end
