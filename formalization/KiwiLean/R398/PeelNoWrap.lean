import KiwiLean.R398.PeelZoom

/-!
# No winding ambiguity at the auxiliary marks

Rather than assuming a short lift at each marked point, use the
old marks' separation from the tip and the fact that new offsets
represent actual counterclockwise angles in a single turn.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open KiwiLean.R404.Triangular Set Filter MeasureTheory Metric Real Cardy Boundary
open scoped Topology
noncomputable section

theorem no_wrap {a b u : ℝ} (up : 0 < u) (branch : |b-a| ≤ 2*π-u)
    (close : 2*dist (direction b) (direction a) ≤ u/4) : |b-a| ≤ u/4 := by
  obtain ⟨k,le⟩ := Boundary.lift b a
  obtain ⟨l,r⟩ := abs_le.mp (le.trans close)
  obtain ⟨low,high⟩ := abs_le.mp branch
  rcases lt_trichotomy k 0 with neg|eq|pos
  · have cmp : (k:ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt neg
    linarith only [mul_le_mul_of_nonneg_right cmp two_pi_pos.le,low,r,up]
  · simpa only [eq,Int.cast_zero,zero_mul,sub_zero] using le.trans close
  · have cmp : (1:ℝ) ≤ k := by exact_mod_cast Int.add_one_le_of_lt pos
    linarith only [mul_le_mul_of_nonneg_right cmp two_pi_pos.le,high,l,up]

namespace Zoom

variable {V W : Set Site} {p : Site} {D : Pointed V} {E : Pointed W}
    {u δ : ℝ} (Z : Zoom D E p u δ)
include Z

theorem pos : 0 < u := by linarith only [Z.tiny.pos]

theorem signed : |D.step E| ≤ u/4 := by
  linarith only [Z.toExchange.tip_step Z.diameter Z.rp Z.tiny,Z.pos]

theorem retained {a b : ℝ} (same : D.physical E b = D.edge a)
    (branch : |b-a| ≤ 2*π-u) : |b-a| ≤ u/4 := by
  apply no_wrap Z.pos branch
  have cmp := (Z.toExchange.matching Z.diameter Z.rp Z.rs).displacement Z.tiny b
  change dist (D.change E (direction b)) (direction b) ≤ _ at cmp
  rw [D.disk_value E same,dist_comm] at cmp
  linarith only [cmp,Z.pos]

theorem untouched (small : u ≤ 1/100) {a : ℝ} (sep : 1/2 ≤ distEnd a) :
    D.edge a ∉ tile p := by
  intro hit
  obtain ⟨l,r⟩ := le_min_iff.mp sep
  have cmp := Z.diameter p Z.member _ hit _ Z.start
  rw [← D.relative_dist,← D.edge_zero,D.relative_edge,D.relative_edge] at cmp
  have h := no_wrap (a := 0) (b := a) Z.pos
    (by rw [abs_le];constructor <;> linarith only [l,r,small,two_le_pi])
    (by linarith only [cmp,Z.tiny.le,Z.pos])
  linarith only [(abs_le.mp h).2,l,small]

theorem auxiliary (small : u ≤ 1/100) {a b : ℝ} (sep : 1/2 ≤ distEnd a)
    (range : b ∈ Icc 0 (2*π)) (same : E.edge b = D.edge a) :
    Z.transition.Forward a (b+D.step E) ∧ 1/4 ≤ b := by
  have phys := (D.join E b).trans same
  obtain ⟨l,r⟩ := le_min_iff.mp sep
  obtain ⟨sl,sr⟩ := abs_le.mp Z.signed
  have branch : |b+D.step E-a| ≤ 2*π-u := by
    rw [abs_le];constructor <;> linarith only [range.1,range.2,l,r,sl,sr,small]
  have near := Z.retained phys branch
  have lo := (abs_le.mp near).1
  refine ⟨⟨by linarith only [near,Z.pos],by linarith only [lo,l,small],?_,?_⟩,
    by linarith only [sr,lo,l,small]⟩
  · rw [Z.value]
    exact D.disk_value E phys
  · exact Z.outside (by rw [phys];exact Z.untouched small sep)

end Zoom
end
end KiwiLean.R398.Arm.Transform.Stop.Peel
