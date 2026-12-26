import KiwiLean.R404.RingRoughWallCrop

/-! Each pair of axial levels is separated by a fixed positive fraction
of the mesh radius or has a bounded directed difference. In particular
an aligned terminal has an eventually stable emptiness predicate. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
variable {L : Lines} {p q : Tile} {f g : Level} {H : Probe}

def Spaced (f g : Level) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c*meshRadius n ≤ (g n:ℝ) - f n

theorem Tracks.span (a : Tracks L f) (b : Tracks L g) :
    Spaced f g ∨ ∃ K : ℕ, ∀ᶠ n in atTop, g n ≤ f n + K := by
  obtain ⟨x,d,h⟩ := a
  obtain ⟨y,e,k⟩ := b
  rcases lt_trichotomy x y with lt|rfl|gt
  · left
    refine ⟨(y-x)/2,by linarith,?_⟩
    have low := (L.tracks x).add d
    have high := (L.tracks y).add e
    unfold Slope at *
    filter_upwards [h,k,(high.sub low).eventually_const_lt
      (show (y-x)/2 < y-x by linarith)] with n i j big
    rw [i,j]
    exact ((le_div_iff₀ (mesh_pos n)).mp (by simpa only [sub_div] using big.le))
  · right
    refine ⟨(e-d).toNat,?_⟩
    filter_upwards [h,k] with n i j
    omega
  right
  refine ⟨0,?_⟩
  filter_upwards [h,k,((L.tracks y).add e).order ((L.tracks x).add d) gt] with n i j small
  omega

theorem Tracks.decide (a : Tracks L f) (b : Tracks L g) :
    (∀ᶠ n in atTop, f n ≤ g n) ∨ ∀ᶠ n in atTop, g n < f n := by
  by_cases le : ∀ᶠ n in atTop, f n ≤ g n
  · exact .inl le
  right
  obtain ⟨x,d,h⟩ := a
  obtain ⟨y,e,k⟩ := b
  rcases lt_trichotomy x y with lt|rfl|gt
  · exfalso; apply le
    filter_upwards [h,k,((L.tracks x).add d).order ((L.tracks y).add e) lt] with n i j small
    omega
  · have de : e < d := by
      by_contra! contra; apply le
      filter_upwards [h,k] with n i j; omega
    filter_upwards [h,k] with n i j; omega
  filter_upwards [h,k,((L.tracks y).add (e+1)).order ((L.tracks x).add d) gt] with n i j small
  omega

def Live (p : Tile) := ∀ᶠ n in atTop, ((p n).sites).Nonempty

theorem Aligned.live (h : Aligned L p) (ok : ¬Tiny H p q) : Live p := by
  have enough (nil : ∀ᶠ n in atTop, (p n).sites = ∅) : False := by
    apply ok
    intro K
    filter_upwards [nil] with n no
    refine ⟨((q n).xhi+1+↑(K*20),0),20,le_rfl,by simp [no],?_⟩
    rintro x ⟨_,hx,_,_⟩ _ near
    rw [boxAround_eq_prod] at near
    have eq : (q n).xhi + 1 + ↑(K*20) - ↑(K*20) ≤ x.1 := near.1.1
    omega
  rcases h.xl.decide h.xh with xl|x
  · rcases h.yl.decide h.yh with yl|y
    · filter_upwards [xl,yl] with n a b
      exact ⟨((p n).xlo,(p n).ylo),le_rfl,a,le_rfl,b⟩
    exfalso; apply enough
    filter_upwards [y] with n bad
    exact eq_empty_iff_forall_notMem.mpr fun _ hz => bad.not_ge (hz.2.2.1.trans hz.2.2.2)
  exfalso; apply enough
  filter_upwards [x] with n bad
  exact eq_empty_iff_forall_notMem.mpr fun _ hz => bad.not_ge (hz.1.trans hz.2.1)

#print axioms Tracks.span
#print axioms Aligned.live
end Banks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
