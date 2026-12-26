import KiwiLean.R404.RingRoughMeanGrowth

/-! The translated extension loses only the small cost of terminal
rounding. The same modulus works for zero or one step of the
original scale, and for all smaller scale increments. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
namespace Exact
def mass (E : Set Config) := (siteLaw critical).real E

structure Geometry (D P Q : Rect) : Prop where
  size : Proper D
  first : P.inside D
  last : Q.inside D
  src : Segment P
  dst : Segment Q
  off : Disjoint P.sites Q.sites

variable {P Q D : Rect} {a e : ℕ} {z : Site} {ε : ℝ}

theorem Geometry.compare (h : Geometry D P Q) (b : Bool) (fit : Fits D a z e) (ep : 0 < ε) :
    ∃ K : ℕ, ∀ n : ℕ, K ≤ n → ∀ t : ℕ, t*K ≤ n →
      mass (link D P Q b (n+e*t) \ (shiftConfig (-dilate t z) ⁻¹' link D P Q b (n+a*t))) ≤ ε := by
  obtain ⟨m,mp,cost⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (small_trouble (stretch_rate P) (stretch_rate Q) h.src.live h.dst.live
      (fun n => ⟨inside_stretch h.first n,inside_stretch h.last n⟩) (stretch_remote h.off) ep)).exists
  obtain ⟨N,ok⟩ := eventually_atTop.mp cost
  let K := N+charge P a e z*m+charge Q a e z*m
  refine ⟨K,?_⟩
  intro n hn t ht
  have good {c : ℕ} (h : c*m ≤ K) : c*t ≤ cellsAt (meshRadius (n+a*t)) (1/(m:ℝ)) :=
    afford mp ((Nat.mul_le_mul_left t h).trans ht)
  have miss := shift_miss fit b (n:=n) (P:=P) (Q:=Q) (m:=m) (t:=t)
    (good (by unfold K;omega)) (good (by unfold K;omega))
  apply (measureReal_mono miss).trans
  rw [(measurePreserving_shiftConfig critical _).measureReal_preimage
    (measurable_trouble ..).nullMeasurableSet]
  exact (ok (n+a*t) (by unfold K at hn;omega)).le

theorem Geometry.slow (h : Geometry D P Q) (b : Bool) :
    Slow (fun n => mass (link D P Q b n)) := by
  have fit : Fits D 1 (D.xlo,D.ylo) 0 := by
    simp only [Fits,Nat.cast_one,Nat.cast_zero,sub_zero,mul_one]
    exact ⟨le_rfl,h.size.1.le,le_rfl,h.size.2.le⟩
  intro ε ep
  obtain ⟨K,ok⟩ := h.compare b fit ep
  refine ⟨K,?_⟩
  intro n hn t ht
  have le := ok n hn t ht
  simp only [zero_mul,add_zero,one_mul] at le
  let E := link D P Q b n
  let F := shiftConfig (-dilate t (D.xlo,D.ylo)) ⁻¹' link D P Q b (n+t)
  have cover : E ⊆ F ∪ (E \ F) := by tauto_set
  have high := (measureReal_mono (μ:=siteLaw critical) cover).trans (measureReal_union_le ..)
  apply high.trans
  apply add_le_add _ le
  exact le_of_eq ((measurePreserving_shiftConfig critical _).measureReal_preimage
    (path_ms ..).nullMeasurableSet)

#print axioms Geometry.slow
end Exact
end Banks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
