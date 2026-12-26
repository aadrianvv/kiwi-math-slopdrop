import KiwiLean.R404.RingRoughBarFamily
import KiwiLean.R404.RingRoughBarFinite
import KiwiLean.R404.RingRoughBarComb

/-! Every pair of probes gives an allowed query with
the same clearance. Boolean operations preserve the full
same-field prices also for the closed color. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical


namespace Banks.Exact.Bar

variable {m K R : ℕ}

theorem atom {D : Rect} {u v : Site} (b : Bool)
    (g : Geometry D (rod m u) (rod m v)) (a : clear D u (R*m)) (c : clear D v (R*m))
    (far : R*m < latticeDist u v) : Derived (suite R m) (link D (rod m u) (rod m v) b) := by
  have mem : event D (rod m u) (rod m v) b ∈ suite R m := ⟨_,_,_,_,g,a,c,far,rfl⟩
  cases b
  · have d : Derived (suite R m) (fun n => (link D (rod m u) (rod m v) false n)ᶜ) :=
      Derived.atom mem (fun n => (path_ms ..).compl)
    simpa only [compl_compl] using d.neg
  exact Derived.atom mem (fun n => path_ms ..)

theorem composite (T : Query) (pin : interiorMark T.P T.D) (qin : interiorMark T.Q T.D)
    (sm : 2*reach m < K) (small : R*m < K) :
    Derived (suite R m) (comb T K m) := by
  have d : Derived (suite R m) (join T.D T.P T.Q K m T.color) := by
    refine Derived.some (centers (stretch T.P K))
      (fun u n => {ω | ∃ v ∈ centers (stretch T.Q K),
        ω ∈ link (stretch T.D K) (rod m u) (rod m v) T.color n}) ?_
    intro u hu
    refine Derived.some _ (fun v => link (stretch T.D K) (rod m u) (rod m v) T.color) ?_
    intro v hv
    exact atom _ (geometry T.geometry pin qin sm hu hv)
      (clear_of_inside pin small hu) (clear_of_inside qin small hv)
      (small.trans_le (stretch_gap T.geometry.off (by omega) (member.mp hu) (member.mp hv)))
  unfold comb signed
  split
  · exact d
  exact d.neg

def bundle {ι : Type} (F : ι → Query) (K m : ℕ) : Signal :=
  fun n => {ω | ∀ i, ω ∈ comb (F i) K m n}

theorem bundle_price {ι : Type} [Fintype ι] {F : ι → Query} (free : Query.Free F)
    (sm : 2*reach m < K) (small : R*m < K) (pay : AveragedAt R m) :
    ∃ v, Tendsto (fun n => mass (bundle F K m n)) atTop (𝓝 v) := by
  have h : Derived (suite R m) (bundle F K m) := by
    unfold bundle
    simpa only [Finset.mem_univ,true_implies] using
      Derived.finite Finset.univ (fun i => comb (F i) K m) (fun i _ =>
        composite _ (free.inside i true) (free.inside i false) sm small)
  exact h.priced pay.prices

#print axioms bundle_price

end Banks.Exact.Bar
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
