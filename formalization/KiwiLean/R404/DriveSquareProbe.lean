import KiwiLean.R404.DriveSquareInterior
import KiwiLean.R404.DriveSquareInverse
import KiwiLean.R404.DriveWiredProbe

/-! Interpret the chart clearance in the physical percolation field.
An actual hit forces zero clearance. Missing a fixed enlarged probe
gives a positive lower bound uniform in the configuration and mesh. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

open Metric QuadLimit
namespace Rhombus
open Square

def margin (K : Set ℂ) (n : ℕ) (ω : Config) :=
  clearance (scaled n '' K)
    ((charts n).project '' tileRegion (KiwiLean.R398.Arm.core (sites n) ω))

def hit (K : Set ℂ) (n : ℕ) :=
  {ω | ∃ x ∈ wired (sites n) ω, center x ∈ expand n '' K}

def nearHit (K : Set ℂ) (a : ℝ) (n : ℕ) :=
  {ω | ∃ x ∈ wired (sites n) ω, center x ∈ thickening (a*n) (expand n '' K)}

structure Probe (K : Set ℂ) : Prop where
  comp : IsCompact K
  conn : IsPreconnected K
  zero : 0 ∈ K
  sub : K ⊆ Square.core 1

variable {K : Set ℂ}

theorem Probe.hit_zero (h : Probe K) :
    ∀ᶠ n in atTop, ∀ ω ∈ hit K n, margin K n ω = 0 := by
  filter_upwards [fits h.comp h.sub] with n ok ω hw
  obtain ⟨x,hx,z,hz,p⟩ := hw
  apply le_antisymm _ (clearance_unit _ _).1
  by_contra! pos
  obtain ⟨r,rp,rs⟩ := exists_between pos
  have mem : scaled n z ∈ thickening r (scaled n '' K) :=
    self_subset_thickening rp _ (mem_image_of_mem _ hz)
  obtain ⟨w,inW,same⟩ := fits_of_lt_clearance rs mem
  have back := congrArg (charts n).map same
  unfold scaled at back
  rw [(charts n).right (subset_closure (tileRegion_mono (core_subset _ _) inW)),
    (charts n).right (subset_closure (ok hz)),p] at back
  exact wired_out hx (back ▸ inW)

theorem Probe.far_positive (h : Probe K) {a : ℝ} (ap : 0 < a) :
    ∃ δ > (0:ℝ), ∀ᶠ n in atTop, ∀ ω ∉ nearHit K a n, δ ≤ margin K n ω := by
  obtain ⟨_,d,dp,room⟩ := radial_interior h.comp h.conn h.zero h.sub
  let δ := min 1 (min d ((a/2)*d/6))
  have p : 0 < δ := by unfold δ;positivity
  refine ⟨δ,p,?_⟩
  filter_upwards [room,fits h.comp h.sub,eventually_ge_atTop (1:ℕ),
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (4/a))]
    with n inner fit big enough ω out
  have wide := (div_lt_iff₀ ap).mp enough
  let J := expand n '' K
  have jp : 0 < a/2*n := by linarith
  have cn : IsPreconnected J := h.conn.image _ (by unfold expand;fun_prop)
  have zero : 0 ∈ J := ⟨_,h.zero,by simp [expand]⟩
  have kept : thickening (a/2*n) J ⊆
      tileRegion (KiwiLean.R398.Arm.core (sites n) ω) := by
    refine protected_probe isOpen_thickening (connected_thickening cn zero jp)
      (self_subset_thickening jp _ zero) ?_
    intro x hx y hy
    obtain ⟨w,hw,near⟩ := mem_thickening_iff.mp hy
    have le : a*n ≤ dist (center x) w := not_lt.mp fun lt =>
      out ⟨x,hx,mem_thickening_iff.mpr ⟨w,hw,lt⟩⟩
    rw [dist_comm]
    linarith only [wide,near,le,dist_triangle (center x) y w]
  apply clearance_ge p.le (min_le_left _ _)
  intro w hw
  obtain ⟨_,⟨z,hz,rfl⟩,near⟩ := mem_thickening_iff.mp hw
  obtain ⟨inW,small⟩ := inverse_control big dp (fit hz) (inner z hz)
    (near.trans_le (min_le_right _ _))
  exact ⟨_,kept (mem_thickening_iff.mpr ⟨_,mem_image_of_mem _ hz,small⟩),
    (charts n).left (ball_subset_closedBall inW)⟩

#print axioms Probe.hit_zero
#print axioms Probe.far_positive

end Rhombus

end
end KiwiLean.R404.Triangular.Drive
