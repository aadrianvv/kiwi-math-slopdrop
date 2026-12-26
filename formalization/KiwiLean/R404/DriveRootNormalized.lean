import KiwiLean.R404.DriveRootImage
import KiwiLean.R404.DriveRootProbe

/-! After re-rooting, the pointed chart images of the entire probe
converge uniformly and the new angular widths also converge. -/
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
variable {K : Set ℂ} {W : ℕ → Set Site} {u : ℂ}
  {D : ∀ n, Pointed (sites n)} {F : ∀ n, Pointed (shifted k x n)}
  {width : ℕ → ℝ} {w : ℝ} (h : Target k x K)
  (eq : ∀ n, (D n).toDiskMap = charts n)
  (dir : Tendsto (fun n => (D n).d) atTop (𝓝 u))
  (matchF : ∀ n, Aligned (D (k*n)) (F n))

theorem direction_unit (lim : Tendsto (fun n => (D n).d) atTop (𝓝 u)) :
    ‖u‖ = 1 := by
  apply tendsto_nhds_unique lim.norm
  simpa only [Pointed.unit] using
    (show Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) from tendsto_const_nhds)

include h eq matchF

theorem seen_eq : ∀ᶠ n in atTop, EqOn (seen (F n))
    (picture k x (fun n => (D (k*n)).d) n) K := by
  filter_upwards [h.toInside.scale.eventually (fits h.comp h.sub)] with n ok z hz
  change (F n).relative (physical k x n z) = _
  refine (matchF n _ (subset_closure (relative_fit ok hz))).trans ?_
  rw [physical,add_sub_cancel,eq (k*n)]
  rfl

include dir

theorem seen_limit :
    TendstoUniformlyOn (fun n => seen (F n)) (view k x u) atTop K := by
  intro s hs
  filter_upwards [h.seen_eq eq matchF,
    h.converge (direction_unit dir) (dir.comp h.toInside.scale) s hs] with n same close z hz
  rw [same hz]
  exact close _ hz

theorem seen_room :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ n in atTop, ∀ z ∈ K, ‖seen (F n) z‖ ≤ 1-r := by
  obtain ⟨r,rp,room⟩ := h.room (direction_unit dir) (dir.comp h.toInside.scale)
  refine ⟨r,rp,?_⟩
  filter_upwards [h.seen_eq eq matchF,room] with n same inner z hz
  rw [same hz]
  exact inner z hz

theorem widths (lim : Tendsto width atTop (𝓝 w))
    (paint : ∀ᶠ n in atTop, Painting (D n) (W n) (width n)) :
    ∃ (s : ℕ → ℝ) (t : ℝ), Tendsto s atTop (𝓝 t) ∧
      ∀ᶠ n in atTop, Painting (F n) (shift (W (k*n)) (location x n)) (s n) := by
  have large := h.toInside.scale
  have move := lift_limit h.at_anchor (direction_unit dir) h.anchor_limit
    (dir.comp large) (lim.comp large)
  refine ⟨_,_,move,?_⟩
  filter_upwards [large.eventually paint] with n ok
  have next := (matchF n).paint (h.toInside.mem n) ok
  rwa [eq (k*n)] at next

#print axioms seen_limit
#print axioms widths
end Target

end Observer
end Rhombus

end
end KiwiLean.R404.Triangular.Drive
