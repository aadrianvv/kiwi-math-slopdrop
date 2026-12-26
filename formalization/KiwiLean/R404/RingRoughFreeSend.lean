import KiwiLean.R404.RingRoughFreeWall

/-! The affine change of integer data gives exactly the
translated event. Its discrepancy vanishes by translation stability. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks.Exact

variable {D P Q : Rect} {K n j : ℕ}

theorem send_link (D P Q : Rect) (b : Bool) (K j n : ℕ) :
    link (send K j D) (send K j P) (send K j Q) b n =
      shiftConfig (↑(j*n),↑(j*n)) ⁻¹' link D P Q b (K*n) := by
  let z : Site := (↑(j*n),↑(j*n))
  have s (R : Rect) (x : Site) :
      z+x ∈ (stretch (send K j R) n).sites ↔ x ∈ (stretch R (K*n)).sites := by
    rw [send_mem,show -((↑(j*n),↑(j*n)) : Site)+(z+x) = x from neg_add_cancel_left z x]
  ext ω
  constructor
  · rintro ⟨x,hx,y,hy,w⟩
    refine ⟨_,(send_mem ..).mp hx,_,(send_mem ..).mp hy,w.add_left (-z) ?_⟩
    rintro u ⟨a,c⟩
    exact ⟨(send_mem ..).mp a,by change ω (z+(-z+u)) = b; rwa [add_neg_cancel_left]⟩
  rintro ⟨x,hx,y,hy,w⟩
  refine ⟨_,(s P x).mpr hx,_,(s Q y).mpr hy,w.add_left z ?_⟩
  rintro u ⟨a,c⟩
  exact ⟨(s D _).mpr a,c⟩

namespace Query
def relocate (T : Query) (kp : 0 < K) (j : ℕ) : Query :=
  ⟨_,_,_,T.color,send_geometry T.geometry kp j⟩

theorem slide (T : Query) (ok : Steady T.vote) (j : ℕ) {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ K : ℕ in atTop, ∀ kp : 0 < K, ∀ᶠ n in atTop,
      mass (errors (T.vote (K*n)) ((T.relocate kp j).vote n)) ≤ ε := by
  obtain ⟨D,P,Q,b,h⟩ := T
  have sm : Steady (link D P Q b) := by
    cases b
    · change Steady (fun n => (link D P Q false n)ᶜ) at ok
      simpa only [compl_compl] using ok.neg
    exact ok
  filter_upwards [h.slide sm j ep] with K high kp
  filter_upwards [high] with n pay
  have eq := send_link D P Q b K j n
  cases b
  · change mass (errors (link D P Q false (K*n))ᶜ
      (link (send K j D) (send K j P) (send K j Q) false n)ᶜ) ≤ ε
    have cp (A B : Set Config) : errors Aᶜ Bᶜ = errors A B := by unfold errors;tauto_set
    rwa [cp,eq]
  change mass (errors (link D P Q true (K*n))
    (link (send K j D) (send K j P) (send K j Q) true n)) ≤ ε
  rwa [eq]

#print axioms slide
end Query

end Banks.Exact
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
