import KiwiLean.R404.RingRoughPaintBands

/-! Macroscopic disjointness of cut levels gives large gaps to
every reversed face. Inside a stamped domain each nonempty piece
has large width and height in lattice coordinates. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
variable {A B : Banks} {L : Lines} {f g : Level}

theorem clear_of (a : RatedSet A) (b : RatedSet B)
    (off : ∀ x ∈ grades A, x ∉ grades B) (K M : ℕ) :
    ∀ᶠ n in atTop, ClearOf K M n A B := by
  refine (eventually_all_finset A).mpr fun d hd =>
    (eventually_all_finset B).mpr fun t ht => ?_
  have step (f) (hf : f ∈ margins d) (g) (hg : g ∈ margins t) :
      ∀ᶠ n in atTop, (f n+1 ≤ g n+2*K → f n+1+M ≤ g n) ∧
        (g n+1 ≤ f n+2*K → g n+1+M ≤ f n) := by
    have ne : grade f ≠ grade g := fun eq => off _ (grade_mem hd hf) (eq.symm ▸ grade_mem ht hg)
    exact (forward_gap (a d hd f hf) (b t ht g hg) ne K M).and
      (forward_gap (b t ht g hg) (a d hd f hf) ne.symm K M)
  simp only [margins,Finset.forall_mem_insert,Finset.mem_singleton,forall_eq] at step
  filter_upwards [step.1.1,step.2.1.2.1,step.2.2.1.2.2.1,step.2.2.2.2.2.2] with n xl xh yl yh
  simp only [Broad,Bands,tips]
  omega

theorem ExactCut.length (a : ExactCut L f) (b : ExactCut L g) (M : ℕ) :
    ∀ᶠ n in atTop, f n+1 ≤ g n → f n+1+M ≤ g n := by
  by_cases eq : grade f = grade g
  · have tie := a.same.trans (by rw [eq]; exact b.same.symm : L.cut (grade f) =ᶠ[atTop] g)
    filter_upwards [tie] with n h impossible
    omega
  simpa only [Nat.cast_zero,mul_zero,add_zero] using
    forward_gap a.tracks.limit b.tracks.limit eq 0 M

def Large (M : ℕ) (u : Rect) :=
  ∀ x ∈ u.sites, u.xlo+M ≤ u.xhi ∧ u.ylo+M ≤ u.yhi

theorem Stamped.large (a : Stamped L A) (M : ℕ) :
    ∀ᶠ n in atTop, ∀ d ∈ A, Large M (d n) := by
  refine (eventually_all_finset A).mpr fun d hd => ?_
  have h := a d hd
  simp only [margins,Finset.forall_mem_insert,Finset.mem_singleton,forall_eq] at h
  filter_upwards [h.1.length h.2.1 M,h.2.2.1.length h.2.2.2 M] with n tx ty x hx
  simp only [Rect.sites,mem_ofPred_eq] at hx
  omega

#print axioms clear_of
#print axioms Stamped.large
end Banks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
