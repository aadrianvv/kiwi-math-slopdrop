import KiwiLean.R404.RingRoughFreeEquivalent
import KiwiLean.R398.HexSquareHalf
import KiwiLean.R398.RSWCorner

/-! A tall vertical crossing costs at least a factor two
for each independent square that it must cross. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical


namespace Banks.Exact.Bar

theorem square {n : ℕ} (np : 0 < n) (x y : ℤ) :
    mass (verticalRect x y n n) ≤ 1/2 := by
  let f := fun ω => orientConfig true false (shiftConfig (x,y) ω)
  have pres : MeasurePreserving f (siteLaw critical) (siteLaw critical) :=
    (measurePreserving_orientConfig true false critical).comp
      (measurePreserving_shiftConfig critical _)
  have sub : verticalRect x y n n ⊆ f ⁻¹' horizontalRect 0 0 n n := by
    rintro ω ⟨b,t,hb,ht,p⟩
    let d : Site := (x,y)
    have old : Walk (openSites (shiftConfig d ω) ∩ axisRectangle 0 0 n n) (-d+b) (-d+t) := by
      apply p.add_left
      intro z hz
      refine ⟨?_,?_⟩
      · change ω (d+(-d+z)) = true
        rw [add_neg_cancel_left]
        exact hz.1
      have m := hz.2
      simp only [axisRectangle,mem_prod,mem_Icc,d,Prod.fst_add,Prod.snd_add,Prod.fst_neg,
        Prod.snd_neg] at m ⊢
      omega
    refine ⟨orientSite true false (-d+b),orientSite true false (-d+t),?_,?_,
      old.orient_of_mapsTo true false ?_⟩
    · change -y+b.2 = 0
      omega
    · change -y+t.2 = 0+n
      omega
    intro z hz
    refine ⟨?_,hz.2.2,hz.2.1⟩
    change shiftConfig d ω (orientSite true false (orientSite true false z)) = true
    rw [orientSite_involutive]
    exact hz.1
  apply (measureReal_mono (μ:=siteLaw critical) sub).trans
  rw [pres.measureReal_preimage ((local_horizontalRect ..).measurableSet
    (axisRectangle_finite ..)).nullMeasurableSet,critical_square_crossing_half np]

theorem independent {A B : Set Site} {E F : Set Config}
    (a : SiteLocal A E) (b : SiteLocal B F) (af : A.Finite) (bf : B.Finite)
    (off : Disjoint A B) : mass (E ∩ F) = mass E * mass F := by
  let g := fun p : Config × Config => refresh B p.1 p.2
  have eq : g ⁻¹' (E ∩ F) = E ×ˢ F := by
    ext p
    exact and_congr (a fun _ hx => refresh_out (disjoint_left.mp off hx) _ _)
      (b fun _ hx => refresh_in hx _ _)
  have ms := (a.measurableSet af).inter (b.measurableSet bf)
  unfold mass
  rw [← (refresh_preserves B).measureReal_preimage ms.nullMeasurableSet,eq,measureReal_def,
      Measure.prod_prod,ENNReal.toReal_mul]
  rfl

#print axioms square
#print axioms independent

end Banks.Exact.Bar
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
