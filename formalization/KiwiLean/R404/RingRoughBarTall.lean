import KiwiLean.R404.RingRoughBarSquare

/-! A strip can be crossed without meeting either of its
vertical sides only at exponentially small cost, in either color. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical


namespace Banks.Exact.Bar

open KiwiLean.R398 (flipColors measurable_flipColors criticalLaw_map_flip)
variable {m n : ℕ}

theorem portion {x y : ℤ} {l h r : ℕ} (p : 0 < h) (le : l+h ≤ r) :
    verticalRect x y n r ⊆ verticalRect x (y+l) n h := by
  rintro ω ⟨b,t,hb,ht,w⟩
  obtain ⟨a,c,i,j,q⟩ := w.crosses_row_slab (by omega : y+l < y+l+(h:ℤ))
    (by omega) (by omega)
  refine ⟨a,c,i,j,?_⟩
  apply q.mono
  exact fun _ z => ⟨z.1.1,z.1.2.1,z.2⟩

theorem tall (np : 0 < n) (x y : ℤ) (m : ℕ) :
    mass (verticalRect x y n (2*m*n)) ≤ (1/2:ℝ)^m := by
  induction m with
  | zero =>
    rw [pow_zero]
    exact measureReal_le_one
  | succ m ih =>
    let l := 2*m*n+n
    let B := verticalRect x (y+l) n n
    have right : verticalRect x y n (2*(m+1)*n) ⊆ B :=
      portion np (by unfold l; rw [mul_add,add_mul,mul_one];omega)
    rcases m with _|m
    · exact (measureReal_mono right).trans ((square np _ _).trans_eq (pow_one _).symm)
    let A := verticalRect x y n (2*(m+1)*n)
    have left : verticalRect x y n (2*(m+1+1)*n) ⊆ A := by
      simpa only [Nat.cast_zero,add_zero] using
        (portion (n:=n) (x:=x) (y:=y) (l:=0) (h:=2*(m+1)*n) (r:=2*(m+1+1)*n)
          (by positivity) (by rw [mul_add 2 (m+1),add_mul];omega))
    have off : Disjoint (axisRectangle x y n (2*(m+1)*n)) (axisRectangle x (y+l) n n) := by
      refine disjoint_left.mpr fun z a b => ?_
      have i := a.2.2
      have j := b.2.1
      unfold l at j
      omega
    apply (measureReal_mono (subset_inter left right)).trans
    change mass (A ∩ B) ≤ _
    unfold A B
    rw [independent (local_verticalRect ..) (local_verticalRect ..)
      (axisRectangle_finite ..) (axisRectangle_finite ..) off,pow_succ]
    exact mul_le_mul ih (square np _ _) measureReal_nonneg (by positivity)

def tint (b : Bool) : Config → Config := if b then id else flipColors

theorem color (b : Bool) (ω : Config) : openSites (tint b ω) = {z | ω z = b} := by
  ext z
  cases b <;> simp [openSites,tint,flipColors]

theorem colored (np : 0 < n) (x y : ℤ) (m : ℕ) (b : Bool) :
    mass (tint b ⁻¹' verticalRect x y n (2*m*n)) ≤ (1/2:ℝ)^m := by
  cases b
  · have mp : MeasurePreserving flipColors (siteLaw critical) (siteLaw critical) :=
      ⟨measurable_flipColors,criticalLaw_map_flip⟩
    rw [tint,ite_eq_right (by decide),mass,mp.measureReal_preimage
      ((local_verticalRect ..).measurableSet (axisRectangle_finite ..)).nullMeasurableSet]
    exact tall np _ _ _
  exact tall np _ _ _

#print axioms colored

end Banks.Exact.Bar
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
