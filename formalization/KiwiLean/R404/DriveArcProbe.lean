import KiwiLean.R404.DriveArcMean
import KiwiLean.R404.DriveProbeVote

/-! A wired arc detects a connected physical probe through zero.
Margin is measured in the unrotated chart, with a uniform lower
bound when the arc fails to reach the enlarged probe. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section
open Metric QuadLimit Boundary
namespace Rhombus
open Square

namespace ArcRead

local notation "crit" => siteLaw critical

def gap (W : ℕ → Set Site) (K : Set ℂ) (n : ℕ) (ω : Config) :=
  clearance (scaled n '' K)
    ((charts n).project '' tileRegion (Shadow.region (sites n) (W n) ω))

def hit (W : ℕ → Set Site) (K : Set ℂ) (n : ℕ) :=
  {ω | ∃ x ∈ future (sites n) (W n) ω, center x ∈ expand n '' K}

def near (W : ℕ → Set Site) (K : Set ℂ) (a : ℝ) (n : ℕ) :=
  {ω | ∃ x ∈ future (sites n) (W n) ω, center x ∈ thickening (a*n) (expand n '' K)}

theorem out {U V : Set Site} {ω : Config} {x : Site}
    (sep : Disjoint U V) (w : x ∈ future U V ω) :
    center x ∉ tileRegion (Shadow.region U V ω) := by
  change center x ∈ (tileRegion (Shadow.region U V ω))ᶜ
  rw [outside_tiles]
  refine mem_union.mpr ⟨x,?_,center_tile _⟩
  intro mem
  have inside := Walk.target_mem mem
  obtain ⟨y,hy,start,walk⟩ := w
  cases walk with
  | refl => exact disjoint_left.mp sep inside.1 hy
  | tail h e => exact inside.2 _ ⟨y,hy,start,h⟩ e.1

variable {W : ℕ → Set Site} {K : Set ℂ} (h : Probe K)
    (sep : ∀ᶠ n in atTop, Disjoint (sites n) (W n))
include h sep

theorem hit_zero : ∀ᶠ n in atTop, ∀ ω ∈ hit W K n, gap W K n ω = 0 := by
  filter_upwards [fits h.comp h.sub,sep] with n ok disj ω hw
  obtain ⟨x,hx,z,hz,p⟩ := hw
  apply le_antisymm _ (clearance_unit _ _).1
  by_contra! pos
  obtain ⟨r,rp,rs⟩ := exists_between pos
  have mem : scaled n z ∈ thickening r (scaled n '' K) :=
    self_subset_thickening rp _ (mem_image_of_mem _ hz)
  obtain ⟨w,inW,same⟩ := fits_of_lt_clearance rs mem
  have back := congrArg (charts n).map same
  unfold scaled at back
  rw [(charts n).right (subset_closure (tileRegion_mono (Shadow.inside _ _ _) inW)),
    (charts n).right (subset_closure (ok hz)),p] at back
  exact out disj hx (back ▸ inW)

theorem far_positive {a : ℝ} (ap : 0 < a) :
    ∃ δ > (0:ℝ), ∀ᶠ n in atTop, ∀ ω ∉ near W K a n, δ ≤ gap W K n ω := by
  obtain ⟨_,d,dp,room⟩ := radial_interior h.comp h.conn h.zero h.sub
  let δ := min 1 (min d ((a/2)*d/6))
  have p : 0 < δ := by unfold δ;positivity
  refine ⟨δ,p,?_⟩
  filter_upwards [room,fits h.comp h.sub,eventually_ge_atTop (1:ℕ),sep,
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (4/a))]
    with n inner fit big disj enough ω miss
  have wide := (div_lt_iff₀ ap).mp enough
  let J := thickening δ (scaled n '' K)
  have ctrl {w : ℂ} (hw : w ∈ J) :
      w ∈ ball (0:ℂ) 1 ∧ ∃ z ∈ K, dist ((charts n).map w) (expand n z) < a/2*n := by
    obtain ⟨_,⟨z,hz,rfl⟩,close⟩ := mem_thickening_iff.mp hw
    obtain ⟨inW,small⟩ := inverse_control big dp (fit hz) (inner z hz)
      (close.trans_le (min_le_right _ _))
    exact ⟨inW,z,hz,small⟩
  have cn := h.conn.image (scaled n)
    ((charts n).back.1.continuousOn.comp (show ContinuousOn (expand n) K by unfold expand;fun_prop) fit)
  have z : (0:ℂ) ∈ scaled n '' K := ⟨0,h.zero,by simp [scaled,expand,(charts n).back_zero]⟩
  have conn := (connected_thickening cn z p).image (charts n).map
    ((charts n).regular.1.continuousOn.mono (fun _ hw => (ctrl hw).1))
  have kept : (charts n).map '' J ⊆ tileRegion (Shadow.region (sites n) (W n) ω) := by
    refine Shadow.protect (domain n) disj conn
      ⟨0,self_subset_thickening p _ z,(charts n).zero⟩
      (image_subset_iff.mpr (fun _ hw => (charts n).into (ctrl hw).1)) ?_
    rintro ⟨x,_,no,y,hy,edge⟩
    obtain ⟨_,⟨w,hw,rfl⟩,tile⟩ := not_disjoint_iff.mp no
    obtain ⟨u,hu,nearby⟩ := (ctrl hw).2
    apply miss
    refine ⟨y,hy,mem_thickening_iff.mpr ⟨_,mem_image_of_mem _ hu,?_⟩⟩
    rw [dist_comm]
    linarith only [wide,nearby,tile_bound tile,unit_distance (adjacent_symm edge),
      dist_triangle (expand n u) ((charts n).map w) (center y),
      dist_triangle ((charts n).map w) (center x) (center y),
      dist_comm (expand n u) ((charts n).map w)]
  apply clearance_ge p.le (min_le_left _ _)
  exact fun w hw => ⟨_,kept (mem_image_of_mem _ hw),(charts n).left (ball_subset_closedBall (ctrl hw).1)⟩

#print axioms hit_zero
#print axioms far_positive

end ArcRead

end Rhombus

end
end KiwiLean.R404.Triangular.Drive
