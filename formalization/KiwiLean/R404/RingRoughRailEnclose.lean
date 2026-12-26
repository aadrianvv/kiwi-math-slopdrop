import KiwiLean.R404.RingRoughRailCanonical

/-! All initial walls fit strictly in a fixed physical window. The
full old domain is eventually unchanged by inserting this window. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
def surround (c : ℝ) : Seam.Window := ⟨-c,c,-c,c⟩

def Bounds (A : Banks) (c : ℝ) :=
  ∀ d ∈ A, ∀ f ∈ margins d, -c < grade f ∧ grade f < c

variable {A : Banks} {p q : Tile} {c : ℝ}

theorem surrounds (A : Banks) : ∃ c : ℝ, 0 < c ∧ Bounds A c := by
  obtain ⟨M,h⟩ := ((grades A).finite_toSet.image (fun x => |x|)).bddAbove
  refine ⟨|M|+1,by positivity,?_⟩
  intro d hd f hf
  have sm : |grade f| ≤ M := h ⟨grade f,grade_mem hd hf,rfl⟩
  exact abs_lt.mp (by linarith [le_abs_self M])

theorem Bounds.regular (b : Bounds A c) (a : RatedSet A) (cp : 0 < c) :
    Regular A (surround c) := by
  have lt : -c < c := by linarith
  refine ⟨a,lt,lt,?_⟩
  intro t ht
  obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨d,h,m⟩ := Finset.mem_biUnion.mp hf
  obtain ⟨lo,hi⟩ := b d h f m
  exact ⟨lo.ne',hi.ne,lo.ne',hi.ne⟩

theorem Bounds.slab (b : Bounds A c) (a : RatedSet A) :
    ∀ᶠ n in atTop, Banks.slab A (surround c) n = sites A n := by
  have small : ∀ᶠ n in atTop, ∀ d ∈ A, ∀ f ∈ margins d,
      baseLine (-c) n ≤ f n ∧ f n ≤ baseLine c n := by
    refine (eventually_all_finset A).mpr fun d hd =>
      (eventually_all_finset (margins d)).mpr fun f hf => ?_
    have slope := (a d hd f hf).grade_ok
    have low : Slope (baseLine (-c)) (-c) := Slope.floor _
    have high : Slope (baseLine c) c := Slope.floor _
    exact (low.order slope (b d hd f hf).1).and (slope.order high (b d hd f hf).2)
  filter_upwards [small] with n ok
  apply inter_eq_self_of_subset_left
  rintro x ⟨d,hd,hx⟩
  have bounds := ok d hd
  simp only [margins,Finset.forall_mem_insert,Finset.mem_singleton,forall_eq] at bounds
  simp only [drawn,Rect.sites,surround,Set.mem_ofPred_eq] at hx ⊢
  omega

variable {L : Lines} {f g : Level}

theorem Tracks.offset (a : Tracks L f) (b : Tracks L g) (eq : grade f = grade g) :
    ∃ z : ℤ, ∀ᶠ n in atTop, f n = g n + z := by
  obtain ⟨x,i,h⟩ := a
  obtain ⟨y,j,k⟩ := b
  have l : Slope f x := ((L.tracks x).add i).congr' (h.mono fun _ e => by simp only [e])
  have r : Slope g y := ((L.tracks y).add j).congr' (k.mono fun _ e => by simp only [e])
  rw [l.grade_eq,r.grade_eq] at eq
  subst y
  refine ⟨i-j,?_⟩
  filter_upwards [h,k] with n one two
  omega

theorem Aligned.tracks (a : Aligned L p) : ∀ f ∈ margins p, Tracks L f := by
  simp only [margins,Finset.forall_mem_insert,Finset.mem_singleton,forall_eq]
  exact ⟨a.xl.sub 1,a.xh,a.yl.sub 1,a.yh⟩

theorem Aligned.tip (a : Aligned L p) (old : AlignedSet L A)
    (live : Live p) (long : Long p) (sub : ∀ n, (p n).sites ⊆ sites A n)
    (bounds : ∀ f ∈ margins p, -c < grade f ∧ grade f < c) :
    Tip A (surround c) p := by
  refine ⟨a.rated,live,long,Eventually.of_forall sub,?_,?_,?_⟩
  · intro f hf g hg
    obtain ⟨d,hd,h⟩ := Finset.mem_biUnion.mp hg
    exact (a.tracks f hf).offset ((old d hd).tracks g h)
  · intro f hf
    obtain ⟨l,r⟩ := bounds f (by rw [marginal];exact Finset.mem_union_left _ hf)
    exact ⟨l.ne',r.ne⟩
  intro f hf
  obtain ⟨l,r⟩ := bounds f (by rw [marginal];exact Finset.mem_union_right _ hf)
  exact ⟨l.ne',r.ne⟩

#print axioms Bounds.slab
#print axioms Aligned.tip
end Banks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
