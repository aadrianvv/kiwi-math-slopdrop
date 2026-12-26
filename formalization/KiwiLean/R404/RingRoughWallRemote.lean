import KiwiLean.R404.RingRoughWallSpan

/-! Any aligned pair has a bounded lattice gap or a macroscopic gap.
If the latter is retained after the one-arm estimate then both clipped
terminal rectangles have macroscopic length. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
variable {L : Lines} {p q : Tile} {H : Probe}

def Remote (p q : Tile) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ x ∈ (p n).sites, ∀ y ∈ (q n).sites,
    c*meshRadius n ≤ (latticeDist x y:ℝ)

def Near (p q : Tile) : Prop :=
  ∃ K : ℕ, ∀ᶠ n in atTop, ∃ x ∈ (p n).sites, ∃ y ∈ (q n).sites, latticeDist x y ≤ K

def Long (p : Tile) : Prop :=
  Spaced (fun n => (p n).xlo) (fun n => (p n).xhi) ∨
  Spaced (fun n => (p n).ylo) (fun n => (p n).yhi)

theorem Remote.symm (far : Remote p q) : Remote q p := by
  obtain ⟨c,cp,h⟩ := far
  refine ⟨c,cp,?_⟩
  filter_upwards [h] with n ok x hx y hy
  rw [latticeDist_comm]
  exact ok y hy x hx

theorem Remote.long (far : Remote p q) (a : Aligned L p) (live : Live p)
    (ok : ¬Tiny H p q) : Long p := by
  rcases a.xl.span a.xh with xl|⟨k,small⟩
  · exact .inl xl
  rcases a.yl.span a.yh with yl|⟨l,thin⟩
  · exact .inr yl
  obtain ⟨c,cp,high⟩ := far
  exfalso; apply ok
  let r := max 20 (max k l)
  intro K
  filter_upwards [live,small,thin,high,(mesh_big.const_mul_atTop cp).eventually
    (eventually_gt_atTop ((K*r:ℕ):ℝ))] with n yes xk yl high large
  obtain ⟨x,hx⟩ := yes
  refine ⟨x,r,le_max_left ..,?_,?_⟩
  · intro y hy _
    simp only [Rect.sites,mem_ofPred_eq] at hx hy
    simp only [boxAround,mem_ofPred_eq,latticeDist,siteRadius,Prod.fst_sub,Prod.snd_sub,r]
    omega
  intro y hy _ near
  exact large.not_ge ((high x hx y hy).trans (by exact_mod_cast (show latticeDist x y ≤ K*r from near)))

theorem Aligned.gap (a : Aligned L p) (b : Aligned L q) (pl : Live p) (ql : Live q) :
    Remote p q ∨ Near p q := by
  rcases a.xh.span b.xl with ⟨c,cp,t⟩|⟨i,u⟩
  · left; refine ⟨c,cp,?_⟩
    filter_upwards [t] with n h x hx y hy
    apply h.trans
    have le : (q n).xlo - (p n).xhi ≤ (latticeDist x y:ℤ) := by
      have := hx.2.1;have := hy.1
      simp only [latticeDist,siteRadius,Prod.fst_sub];omega
    exact_mod_cast le
  rcases b.xh.span a.xl with ⟨c,cp,t⟩|⟨j,v⟩
  · left; refine ⟨c,cp,?_⟩
    filter_upwards [t] with n h x hx y hy
    apply h.trans
    have le : (p n).xlo - (q n).xhi ≤ (latticeDist x y:ℤ) := by
      have := hx.1;have := hy.2.1
      simp only [latticeDist,siteRadius,Prod.fst_sub];omega
    exact_mod_cast le
  rcases a.yh.span b.yl with ⟨c,cp,t⟩|⟨k,w⟩
  · left; refine ⟨c,cp,?_⟩
    filter_upwards [t] with n h x hx y hy
    apply h.trans
    have le : (q n).ylo - (p n).yhi ≤ (latticeDist x y:ℤ) := by
      have := hx.2.2.2;have := hy.2.2.1
      simp only [latticeDist,siteRadius,Prod.snd_sub];omega
    exact_mod_cast le
  rcases b.yh.span a.yl with ⟨c,cp,t⟩|⟨l,z⟩
  · left; refine ⟨c,cp,?_⟩
    filter_upwards [t] with n h x hx y hy
    apply h.trans
    have le : (p n).ylo - (q n).yhi ≤ (latticeDist x y:ℤ) := by
      have := hx.2.2.1;have := hy.2.2.2
      simp only [latticeDist,siteRadius,Prod.snd_sub];omega
    exact_mod_cast le
  right; refine ⟨i+j+k+l,?_⟩
  filter_upwards [u,v,w,z,pl,ql] with n hu hv hw hz hp hq
  obtain ⟨x,hx⟩ := hp
  obtain ⟨y,hy⟩ := hq
  simp only [Rect.sites,mem_ofPred_eq] at hx hy
  let X := max (p n).xlo (q n).xlo
  let Y := max (p n).ylo (q n).ylo
  refine ⟨(min X (p n).xhi,min Y (p n).yhi),?_,
    (min X (q n).xhi,min Y (q n).yhi),?_,?_⟩
  · simp only [Rect.sites,mem_ofPred_eq,le_min_iff,min_le_iff,X,Y];omega
  · simp only [Rect.sites,mem_ofPred_eq,le_min_iff,min_le_iff,X,Y];omega
  simp only [latticeDist,siteRadius,Prod.fst_sub,Prod.snd_sub,X,Y]
  omega

#print axioms Remote.long
#print axioms Aligned.gap
end Banks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
