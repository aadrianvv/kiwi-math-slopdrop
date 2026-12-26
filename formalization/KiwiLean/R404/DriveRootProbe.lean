import KiwiLean.R404.DriveRootMap
import KiwiLean.R404.DriveRootInverse
import KiwiLean.R404.DriveRootInterior
import KiwiLean.R404.DriveArcProbe

/-! Detection of actual contacts from the re-rooted painted chart.
The outer terminal and the percolation configuration remain in the
original coordinate system. -/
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
open ArcRead SC.Grid

variable {K : Set ℂ} {W : ℕ → Set Site}

def physical (k : ℕ) (x : Site) (n : ℕ) (z : ℂ) :=
  expand (k*n) z - center (location x n)

def seen (F : Pointed (shifted k x n)) := F.relative ∘ physical k x n

def gap (F : Pointed (shifted k x n)) (W : ℕ → Set Site) (K : Set ℂ) (ω : Config) :=
  clearance (seen F '' K) (F.relative '' tileRegion (Shadow.region (shifted k x n)
    (shift (W (k*n)) (location x n)) ω))

theorem relative_fit (ok : MapsTo (expand (k*n)) K (tileRegion (sites (k*n)))) :
    MapsTo (physical k x n) K (tileRegion (shifted k x n)) :=
  (away (c:=location x n)).comp ok

theorem physical_anchor (kp : 0 < k) : physical k x n (anchor k x) = 0 := by
  rw [physical,expand_anchor kp,sub_self]

theorem disjoint (sep : Disjoint (sites (k*n)) (W (k*n))) :
    Disjoint (shifted k x n) (shift (W (k*n)) (location x n)) :=
  disjoint_left.mpr fun _ hv hw => disjoint_left.mp sep hv hw

variable (h : Target k x K) (F : Pointed (shifted k x n))
    (ok : MapsTo (expand (k*n)) K (tileRegion (sites (k*n))))
    (sep : Disjoint (sites (k*n)) (W (k*n)))

include ok sep

theorem hit_zero {ω : Config} (hw : ω ∈ ArcRead.hit W K (k*n)) :
    gap F W K (shiftConfig (location x n) ω) = 0 := by
  obtain ⟨y,hy,z,hz,p⟩ := hw
  let c := location x n
  apply le_antisymm _ (clearance_unit _ _).1
  by_contra! pos
  obtain ⟨r,rp,rs⟩ := exists_between pos
  have mem : seen F z ∈ thickening r (seen F '' K) :=
    self_subset_thickening rp _ (mem_image_of_mem _ hz)
  obtain ⟨w,inW,same⟩ := fits_of_lt_clearance rs mem
  have back := congrArg (pull F) same
  unfold seen at back
  rw [Function.comp_apply,pull_back F (tileRegion_mono (Shadow.inside _ _ _) inW),
    pull_back F (relative_fit ok hz)] at back
  have eq : physical k x n z = center (-c+y) := by
    apply add_left_cancel (a:=center c)
    rw [← center_add,add_neg_cancel_left]
    exact (add_sub_cancel _ _).trans p
  have path : -c+y ∈ future (shifted k x n) (shift (W (k*n)) c) (shiftConfig c ω) :=
    Recenter.wired.mpr (by rwa [add_neg_cancel_left])
  exact ArcRead.out (disjoint sep) path ((back.trans eq) ▸ inW)

include h

theorem far_positive {a d δ : ℝ} (dp : 0 < d) (p : 0 < δ)
    (sm : δ ≤ min 1 (min d ((a/2)*d/6))) (big : 1 ≤ k*n)
    (wide : 4 < a*(↑(k*n):ℝ)) (inner : ∀ z ∈ K, ‖seen F z‖ ≤ 1-d)
    {ω : Config} (miss : ω ∉ ArcRead.near W K a (k*n)) :
    δ ≤ gap F W K (shiftConfig (location x n) ω) := by
  let c := location x n
  let J := thickening δ (seen F '' K)
  have ctrl {w : ℂ} (hw : w ∈ J) :
      w ∈ ball (0:ℂ) 1 ∧ ∃ z ∈ K, dist (pull F w) (physical k x n z) < a/2*(↑(k*n):ℝ) := by
    obtain ⟨_,⟨z,hz,rfl⟩,close⟩ := mem_thickening_iff.mp hw
    obtain ⟨inW,small⟩ := pull_control F big dp (relative_fit ok hz) (inner z hz)
      (close.trans_le (sm.trans (min_le_right _ _)))
    exact ⟨inW,z,hz,small⟩
  have ct : ContinuousOn F.relative (tileRegion (shifted k x n)) :=
    continuousOn_const.mul F.back.1.continuousOn
  have cn := h.conn.image (seen F) (ct.comp (show ContinuousOn (physical k x n) K by
    unfold physical expand;fun_prop) (relative_fit ok))
  have z : (0:ℂ) ∈ seen F '' K := ⟨_,h.mark,by
    simp [seen,Pointed.relative,physical_anchor h.kp,F.toDiskMap.back_zero]⟩
  have conn := (connected_thickening cn z p).image (pull F)
    ((pull_diff F).continuousOn.mono (fun _ hw => (ctrl hw).1))
  have kept : pull F '' J ⊆ tileRegion (Shadow.region (shifted k x n)
      (shift (W (k*n)) c) (shiftConfig c ω)) := by
    refine Shadow.protect (h.toInside.dom n) (disjoint sep) conn
      ⟨0,self_subset_thickening p _ z,pull_zero F⟩
      (image_subset_iff.mpr (fun _ hw => pull_into F (ctrl hw).1)) ?_
    rintro ⟨u,_,no,y,hy,edge⟩
    obtain ⟨_,⟨w,hw,rfl⟩,tile⟩ := not_disjoint_iff.mp no
    obtain ⟨v,hv,nearby⟩ := (ctrl hw).2
    apply miss
    refine ⟨c+y,Recenter.wired.mp hy,mem_thickening_iff.mpr ⟨_,mem_image_of_mem _ hv,?_⟩⟩
    rw [center_add,show expand (k*n) v = center c+physical k x n v from
      (add_sub_cancel _ _).symm,dist_add_left,dist_comm]
    let t := physical k x n v
    linarith only [wide,nearby,tile_bound tile,unit_distance (adjacent_symm edge),
      dist_triangle t (pull F w) (center y),dist_triangle (pull F w) (center u) (center y),
      dist_comm t (pull F w)]
  exact clearance_ge p.le (sm.trans (min_le_left _ _))
    (fun w hw => ⟨_,kept (mem_image_of_mem _ hw),pull_out F (ctrl hw).1⟩)

#print axioms hit_zero
#print axioms far_positive

end Observer
end Rhombus

end
end KiwiLean.R404.Triangular.Drive
