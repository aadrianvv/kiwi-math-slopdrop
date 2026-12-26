import KiwiLean.R404.DriveRootPaint
import KiwiLean.R404.DriveRootInterior

/-! Uniform convergence of the probe in the translated rooted chart.
The disk automorphisms now vary with the mesh and with the marked
point on the painted boundary. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section
open Metric QuadLimit
namespace Rhombus
open Square Recenter

namespace Observer

variable {k n : ℕ} {x : Site}
open TileDomain.Mapping

namespace Target
variable {K : Set ℂ} {u : ℂ} {d : ℕ → ℂ}

theorem switch_limit {ι : Type} {l : Filter ι} {a z : ℂ} {A D Z : ι → ℂ}
    (small : ‖a‖ < 1) (unit : ‖u‖ = 1) (bound : ‖z‖ ≤ 1) (ta : Tendsto A l (𝓝 a))
    (td : Tendsto D l (𝓝 u)) (tz : Tendsto Z l (𝓝 z)) :
    Tendsto (fun n => switch (A n) (D n) (Z n)) l (𝓝 (switch a u z)) := by
  have move {y : ℂ} {Y : ι → ℂ} (ty : Tendsto Y l (𝓝 y)) (hy : ‖y‖ ≤ 1) :
      Tendsto (fun n => mob (A n) (Y n)) l (𝓝 (mob a y)) :=
    (ty.sub ta).div ((((continuous_star.tendsto a).comp ta).mul ty).const_sub 1) (denom small hy)
  exact ((move td unit.le).inv₀ (norm_ne_zero_iff.mp
    ((mob_unit small unit).trans_ne one_ne_zero))).mul (move tz bound)

def picture (k : ℕ) (x : Site) (d : ℕ → ℂ) (n : ℕ) (z : ℂ) :=
  switch ((charts (k*n)).project (center (location x n))) (d n) (scaled (k*n) z)

def view (k : ℕ) (x : Site) (u z : ℂ) :=
  switch (radial (anchor k x)) u (radial z)

variable (h : Target k x K) (unit : ‖u‖ = 1)
include h unit

theorem limit_cont : ContinuousOn (view k x u) K :=
  fun z hz => switch_limit h.at_anchor unit (h.interior.2 _ hz).le
    tendsto_const_nhds tendsto_const_nhds (h.interior.1 z hz)

theorem converge (dir : Tendsto d atTop (𝓝 u)) :
    TendstoUniformlyOn (picture k x d) (view k x u) atTop K := by
  apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact h.comp).mp
  apply tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr
  intro z hz
  let l := (atTop : Filter ℕ) ×ˢ 𝓝[K] z
  have first : Tendsto Prod.fst l atTop := tendsto_fst
  have second : Tendsto Prod.snd l (𝓝[K] z) := tendsto_snd
  have along : TendstoUniformlyOn (fun p : ℕ × ℂ => scaled (k*p.1)) radial l K :=
    fun _ hu => (h.toInside.scale.comp first).eventually (uniform_scaled h.comp h.sub _ hu)
  have both := switch_limit h.at_anchor unit (h.interior.2 _ hz).le
    (h.anchor_limit.comp first) (dir.comp first)
    (along.tendsto_comp (h.interior.1 z hz) second)
  exact (((h.limit_cont unit z hz).tendsto.comp second).prodMk_nhds both).mono_right
    (nhds_le_uniformity _)

theorem room (dir : Tendsto d atTop (𝓝 u)) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ n in atTop, ∀ z ∈ K, ‖picture k x d n z‖ ≤ 1-r := by
  let f := view k x u
  obtain ⟨z,hz,maximal⟩ := h.comp.exists_isMaxOn ⟨_,h.mark⟩ (h.limit_cont unit).norm
  have small : ‖f z‖ < 1 := by
    unfold f view switch
    rw [norm_mul,norm_inv,mob_unit h.at_anchor unit,inv_one,one_mul]
    exact mem_ball_zero_iff.mp ((mob_into h.at_anchor).into
      (mem_ball_zero_iff.mpr (h.interior.2 z hz)))
  let r := (1-‖f z‖)/2
  have rp : 0 < r := by unfold r;linarith
  refine ⟨r,rp,?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (h.converge unit dir) _ rp] with n ok y hy
  have near : dist (f y) (picture k x d n y) < r := ok y hy
  have cmp : ‖f y‖ ≤ ‖f z‖ := maximal hy
  have dist := dist_triangle (picture k x d n y) (f y) 0
  rw [dist_zero_right,dist_zero_right,dist_comm (picture _ _ _ _ _)] at dist
  unfold r at *
  linarith only [cmp,near,dist]

#print axioms converge
#print axioms room
end Target

end Observer
end Rhombus

end
end KiwiLean.R404.Triangular.Drive
