import KiwiLean.R404.RingRoughLatchSlope

/-! At all sufficiently fine resolutions every normal gate level
misses all old walls, including those tied with the original pivot.
One generic phase deals with every transverse comparison at once. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks.Room.Latch
variable {R : Room} (L : R.Latch)
def Clear (R : Room) (v : Quadrant) (m : ℕ) :=
  ∀ b, ∀ t ∈ grades R.stack, 1/(m:ℝ)^9 + 1/(m:ℝ) < |normal R v m b-t|

theorem clear (R : Room) (v : Quadrant) : ∀ᶠ m : ℕ in atTop, Clear R v m := by
  refine eventually_all.mpr fun b => ?_
  have h := latch_slope_clear (fun i : grades R.stack => i.val) (grade (R.vert b)) (signAxis v b)
  filter_upwards [h] with m good t ht
  exact good ⟨t,ht⟩

variable {v : Quadrant} {m : ℕ}

theorem Clear.normal_off (h : Clear R v m) (b : Bool) {t : ℝ} (ht : t ∈ grades R.stack) :
    normal R v m b ≠ t := by
  have sm := h b t ht
  intro eq
  rw [eq,sub_self,abs_zero] at sm
  exact sm.not_ge (by positivity)

theorem Clear.point_off (h : Clear R v m) {L : R.Latch} (i : L.Label m) (b : Bool)
    {t : ℝ} (ht : t ∈ grades R.stack) :
    L.rate v i b ≠ t ∧ L.rate v i b - 1/(m:ℝ)^9 ≠ t ∧ L.rate v i b + 1/(m:ℝ)^9 ≠ t := by
  unfold rate
  split
  · have sm := h b t ht
    have nonneg : 0 ≤ 1/(m:ℝ) := by positivity
    have pos : 0 ≤ 1/(m:ℝ)^9 := by positivity
    refine ⟨h.normal_off b ht,?_,?_⟩
    · intro eq
      rw [← eq,sub_sub_cancel,abs_of_nonneg pos] at sm
      linarith
    intro eq
    rw [← eq,show normal R v m b-(normal R v m b+1/(m:ℝ)^9) = -(1/(m:ℝ)^9) by ring,
      abs_neg,abs_of_nonneg pos] at sm
    linarith
  have off := L.off t ht
  have a := off ((i.2.val:ℚ)*(1/(m:ℚ)^9))
  have b := off ((i.2.val:ℚ)*(1/(m:ℚ)^9)-1/(m:ℚ)^9)
  have c := off ((i.2.val:ℚ)*(1/(m:ℚ)^9)+1/(m:ℚ)^9)
  push_cast at a b c
  simpa only [tang,sub_eq_add_neg,add_assoc] using And.intro a (And.intro b c)

def pad (m : ℕ) : ℚ := 1/(m:ℚ)^9+1/(m:ℚ)

theorem buffer_off (i : L.Label m) {t : ℝ} (ht : t ∈ grades R.stack) (d : ℚ) :
    t+d ≠ L.tang i - (1/(m:ℝ)^9+1/(m:ℝ)) ∧ L.tang i + (1/(m:ℝ)^9+1/(m:ℝ)) ≠ t+d := by
  have a := L.off t ht ((i.2.val:ℚ)*(1/(m:ℚ)^9)-pad m-d)
  have b := L.off t ht ((i.2.val:ℚ)*(1/(m:ℚ)^9)+pad m-d)
  unfold pad at a b
  push_cast at a b
  unfold tang
  constructor
  · intro eq; apply a; linarith only [eq]
  intro eq; apply b; linarith only [eq]

#print axioms clear
#print axioms Clear.point_off
end Banks.Room.Latch
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
