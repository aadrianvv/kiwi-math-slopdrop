import KiwiLean.R404.RingRoughExactMesh

/-! Passing to the divisible mesh changes no physical slope. In a
sufficiently small outward rounding of separated live terminals, the
terminal boxes are still disjoint at every sufficiently large mesh. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
namespace Exact
theorem slope {f : Level} {x : ℝ} (a : Slope f x) : Slope (f ∘ index) x := by
  unfold Slope at *
  have sm := (a.comp index_high).mul ratio
  rw [mul_one] at sm
  apply sm.congr
  intro n
  simp only [Function.comp_apply]
  rw [← mul_div_assoc,div_mul_cancel₀ _ (mesh_pos _).ne']

def tile (w : RationalWindow) : Tile := w.tile ∘ index

theorem comp_limit {d : Tile} {w : Seam.Window} (a : Limit d w)
    (u : ℕ → ℕ) (rate : ∀ {f x}, Slope f x → Slope (f ∘ u) x) :
    Limit (d ∘ u) w := by
  constructor
  · simpa only [Function.comp_def] using rate a.xl
  · simpa only [Function.comp_def] using rate a.xh
  · simpa only [Function.comp_def] using rate a.yl
  simpa only [Function.comp_def] using rate a.yh

theorem limit (w : RationalWindow) : Limit (tile w) w.real := comp_limit w.rate index slope

theorem project {p : Rect} (live : p.sites.Nonempty) {z : Site} {r : ℕ}
    (mem : z ∈ (p.grow r).sites) : ∃ x ∈ p.sites, latticeDist x z ≤ r := by
  obtain ⟨x,hx⟩ := live
  have clamp (a b t : ℤ) (lo : a ≤ b) (l : a-r ≤ t) (h : t ≤ b+r) :
      ∃ u, a ≤ u ∧ u ≤ b ∧ (t-u).natAbs ≤ r := by
    refine ⟨max a (min b t),?_⟩
    omega
  obtain ⟨u,ul,uh,up⟩ := clamp _ _ _ (hx.1.trans hx.2.1) mem.1 mem.2.1
  obtain ⟨v,vl,vh,vp⟩ := clamp _ _ _ (hx.2.2.1.trans hx.2.2.2) mem.2.2.1 mem.2.2.2
  refine ⟨(u,v),⟨ul,uh,vl,vh⟩,?_⟩
  simp only [latticeDist,siteRadius,Prod.fst_sub,Prod.snd_sub]
  exact max_le up vp

variable {p q : Tile}

theorem separate (lp : Live p) (lq : Live q) (far : Remote p q) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ n in atTop,
      let r := cellsAt (meshRadius n) (1/(m:ℝ))
      Disjoint ((p n).grow r).sites ((q n).grow r).sites := by
  obtain ⟨c,cp,h⟩ := far
  have sm : Tendsto (fun m : ℕ => 1/(m:ℝ)) atTop (𝓝 0) := by
    simpa only [one_div,Function.comp_def] using
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop :
        Tendsto (fun m : ℕ => (m:ℝ)⁻¹) atTop (𝓝 0))
  filter_upwards [sm.eventually_lt_const (half_pos cp)] with m small
  have low := (cellsAt_scaled meshRadius mesh_pos mesh_big
    (p:=1/(m:ℝ)) (by positivity)).eventually_lt_const small
  filter_upwards [lp,lq,h,low] with n a b gap r
  apply disjoint_left.mpr
  intro z hz hq
  obtain ⟨x,hx,u⟩ := project a hz
  obtain ⟨y,hy,v⟩ := project b hq
  have sum := (latticeDist_triangle x z y).trans
    (Nat.add_le_add u ((latticeDist_comm _ _).trans_le v))
  rw [div_lt_iff₀ (mesh_pos n)] at r
  have up := Nat.cast_le (α:=ℝ) |>.mpr sum
  rw [Nat.cast_add] at up
  linarith only [gap x hx y hy,up,r]

#print axioms separate
end Exact
end Banks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
