import KiwiLean.R404.TriangularRectPivotalArms
import KiwiLean.R404.TriangularPivotalProducts

/-! # Distance to the two closest sides of a crossing board

The nearer horizontal/vertical depths pick the short pivotal
branch. The other three branches reach a second, larger scale.
The two tests occupy disjoint boxes/annuli and have their literal
independent-law product bound. -/

namespace KiwiLean.R404.Triangular.RectPivotal

open Set Real MeasureTheory
open KiwiLean.R404.Triangular.Pivotal
open scoped ENNReal Classical
noncomputable section

def leftDepth (x : Site) : ℕ := x.1.toNat
def rightDepth (w : ℕ) (x : Site) : ℕ := ((w:ℤ)-x.1).toNat
def bottomDepth (x : Site) : ℕ := x.2.toNat
def topDepth (h : ℕ) (x : Site) : ℕ := ((h:ℤ)-x.2).toNat

def horizontalDepth (w : ℕ) (x : Site) : ℕ := min (leftDepth x) (rightDepth w x)
def verticalDepth (h : ℕ) (x : Site) : ℕ := min (bottomDepth x) (topDepth h x)
def nearestDepth (w h : ℕ) (x : Site) : ℕ := min (horizontalDepth w x) (verticalDepth h x)
def fartherDepth (w h : ℕ) (x : Site) : ℕ := max (horizontalDepth w x) (verticalDepth h x)

theorem sideDepth_sum {w h : ℕ} {x : Site} (hx : x∈axisRectangle 0 0 w h) :
    leftDepth x+rightDepth w x=w ∧ bottomDepth x+topDepth h x=h := by
  obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := hx
  change 0 ≤ x.1 at a
  change x.1≤0+(w:ℤ) at b
  change 0 ≤ x.2 at c
  change x.2≤0+(h:ℤ) at d
  unfold leftDepth rightDepth bottomDepth topDepth
  omega

theorem fartherDepth_le {w h : ℕ} {x : Site} (hx : x∈axisRectangle 0 0 w h) :
    fartherDepth w h x≤max w h := by
  obtain ⟨a,b⟩ := sideDepth_sum hx
  unfold fartherDepth horizontalDepth verticalDepth
  omega

theorem left_outside_box {x z : Site} {t : ℕ} (ht : t<leftDepth x) (hz : z.1=0) :
    z∉boxAround x t := by
  intro hit
  change max (z.1-x.1).natAbs (z.2-x.2).natAbs≤t at hit
  have H := (max_le_iff.mp hit).1
  unfold leftDepth at ht
  rw [hz] at H
  omega

theorem right_outside_box {w : ℕ} {x z : Site} {t : ℕ} (ht : t<rightDepth w x) (hz : z.1=(w:ℤ)) :
    z∉boxAround x t := by
  intro hit
  change max (z.1-x.1).natAbs (z.2-x.2).natAbs≤t at hit
  have H := (max_le_iff.mp hit).1
  unfold rightDepth at ht
  rw [hz] at H
  omega

theorem bottom_outside_box {x z : Site} {t : ℕ} (ht : t<bottomDepth x) (hz : z.2=0) :
    z∉boxAround x t := by
  intro hit
  change max (z.1-x.1).natAbs (z.2-x.2).natAbs≤t at hit
  have H := (max_le_iff.mp hit).2
  unfold bottomDepth at ht
  rw [hz] at H
  omega

theorem top_outside_box {h : ℕ} {x z : Site} {t : ℕ} (ht : t<topDepth h x) (hz : z.2=(h:ℤ)) :
    z∉boxAround x t := by
  intro hit
  change max (z.1-x.1).natAbs (z.2-x.2).natAbs≤t at hit
  have H := (max_le_iff.mp hit).2
  unfold topDepth at ht
  rw [hz] at H
  omega

def fartherThree (w h : ℕ) (x : Site) (s t : ℕ) (ω : Config) : Prop :=
  if horizontalDepth w x≤verticalDepth h x
  then ThreeAnnulus ω x s t
  else ThreeAnnulus (R398.flipColors ω) x s t

theorem pivotal_four_near {w h : ℕ} (hw : 0<w) (hh : 0<h) {x : Site} {ω : Config}
    (piv : pivotalRect w h x ω) {t : ℕ} (ht : 1≤t) (near : t<nearestDepth w h x) :
    FourBox ω x t := by
  obtain ⟨W⟩ := exists_crossingPaths hw hh piv
  unfold nearestDepth horizontalDepth verticalDepth at near
  exact W.fourBox ht (left_outside_box (by omega) W.leftSide)
    (right_outside_box (by omega) W.rightSide) (bottom_outside_box (by omega) W.bottomSide)
    (top_outside_box (by omega) W.topSide)

theorem pivotal_three_far {w h : ℕ} (hw : 0<w) (hh : 0<h) {x : Site} {ω : Config}
    (piv : pivotalRect w h x ω) {s t : ℕ} (hs : 2≤s) (hst : s≤t)
    (side : t<fartherDepth w h x) (wbig : 2*t<w) (hbig : 2*t<h) :
    fartherThree w h x s t ω := by
  obtain ⟨W⟩ := exists_crossingPaths hw hh piv
  obtain ⟨hsum,vsum⟩ := sideDepth_sum (W.whiteTiles x W.whiteThrough).1
  by_cases near : horizontalDepth w x≤verticalDepth h x
  · rw [fartherThree,ite_eq_left near]
    have vfar : t<verticalDepth h x := by unfold fartherDepth at side; omega
    have H : t<leftDepth x ∨ t<rightDepth w x := by omega
    apply W.threeAnnulus_whiteShort hs hst
    · exact H.elim (fun a => Or.inl (left_outside_box a W.leftSide))
        (fun a => Or.inr (right_outside_box a W.rightSide))
    · exact bottom_outside_box (by unfold verticalDepth at vfar;omega) W.bottomSide
    · exact top_outside_box (by unfold verticalDepth at vfar;omega) W.topSide
  · rw [fartherThree,ite_eq_right near]
    have hfar : t<horizontalDepth w x := by unfold fartherDepth at side; omega
    have H : t<bottomDepth x ∨ t<topDepth h x := by omega
    apply W.threeAnnulus_blackShort hs hst
    · exact left_outside_box (by unfold horizontalDepth at hfar;omega) W.leftSide
    · exact right_outside_box (by unfold horizontalDepth at hfar;omega) W.rightSide
    · exact H.elim (fun a => Or.inl (bottom_outside_box a W.bottomSide))
        (fun a => Or.inr (top_outside_box a W.topSide))

theorem reads_fartherThree (w h : ℕ) (x : Site) (s t : ℕ) :
    ReadsSites (boxAround x t∩(boxAround x (s-1))ᶜ) {ω | fartherThree w h x s t ω} := by
  intro ω ν same
  by_cases near : horizontalDepth w x≤verticalDepth h x
  · simpa only [fartherThree,ite_eq_left near,mem_ofPred_eq] using reads_threeAnnulus x s t ω ν same
  · have same' : ∀ q∈boxAround x t∩(boxAround x (s-1))ᶜ, R398.flipColors ω q=R398.flipColors ν q :=
      fun q hq => congrArg Bool.not (same q hq)
    simpa only [fartherThree,ite_eq_right near,mem_ofPred_eq] using
      reads_threeAnnulus x s t (R398.flipColors ω) (R398.flipColors ν) same'

def rectPivotalProbability (p : Set.Icc (0:ℝ) 1) (w h : ℕ) (x : Site) : ℝ :=
  (siteLaw p).real {ω | pivotalRect w h x ω}

theorem pivotalRect_product (p : Set.Icc (0:ℝ) 1) {w h : ℕ} (hw : 0<w) (hh : 0<h)
    {x : Site} {a s t : ℕ} (ha : 1≤a) (aNear : a<nearestDepth w h x)
    (s2 : 2≤s) (st : s≤t) (sep : a<s)
    (tFar : t<fartherDepth w h x) (wbig : 2*t<w) (hbig : 2*t<h) :
    rectPivotalProbability p w h x≤(siteLaw p).real {ω | FourBox ω x a} *
      (siteLaw p).real {ω | fartherThree w h x s t ω} := by
  have hD : Disjoint (boxAround x a) (boxAround x t∩(boxAround x (s-1))ᶜ) :=
    Set.disjoint_left.mpr fun _ l r => r.2
      (show latticeDist x _≤s-1 from (show latticeDist x _≤a from l).trans (by omega))
  unfold rectPivotalProbability
  rw [← measureReal_inter_of_reads p (finite_boxAround x a)
    ((finite_boxAround x t).subset inter_subset_left) hD (reads_fourBox x a) (reads_fartherThree w h x s t)]
  exact measureReal_mono (fun _ z =>
    ⟨pivotal_four_near hw hh z ha aNear,pivotal_three_far hw hh z s2 st tFar wbig hbig⟩) (measure_ne_top _ _)

#print axioms pivotalRect_product

end
end KiwiLean.R404.Triangular.RectPivotal

