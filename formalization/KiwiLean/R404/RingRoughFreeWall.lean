import KiwiLean.R404.RingRoughFreeTranslate

/-! Translate an entire scaled rectangle and both its marks
by one integer vector. All instances of one query retain their
relative layout. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks.Exact

variable {D P Q : Rect} {K n j : ℕ}

def tilt (K j : ℕ) (u : ℤ) := u*K+j

def send (K j : ℕ) (P : Rect) : Rect :=
  ⟨tilt K j P.xlo,tilt K j P.xhi,tilt K j P.ylo,tilt K j P.yhi⟩

theorem tilt_strict (kp : 0 < K) (j : ℕ) : StrictMono (tilt K j) :=
  fun _ _ e => add_lt_add_left (mul_lt_mul_of_pos_right e
    (by exact_mod_cast kp : (0:ℤ)<K)) _

theorem send_levels (K j : ℕ) (P : Rect) : levels (send K j P) = tilt K j '' levels P := by
  simp [levels,send]

theorem send_tag (K j : ℕ) (P : Rect) {x : ℤ} (h : x ∈ levels (send K j P)) :
    TaggedLevel K j x := by
  rw [send_levels] at h
  obtain ⟨u,_,rfl⟩ := h
  exact ⟨u,by simp [tilt]⟩

theorem send_mark (h : interiorMark P D) (kp : 0 < K) (j : ℕ) :
    interiorMark (send K j P) (send K j D) := by
  have t := tilt_strict kp j
  exact ⟨t h.1,t h.2.1,t h.2.2.1,t h.2.2.2⟩

theorem send_segment (h : Segment P) (kp : 0 < K) (j : ℕ) : Segment (send K j P) := by
  rcases h with ⟨e,l⟩|⟨e,l⟩
  · exact Or.inl ⟨congrArg (tilt K j) e,tilt_strict kp j l⟩
  exact Or.inr ⟨congrArg (tilt K j) e,tilt_strict kp j l⟩

theorem send_mem (K j n : ℕ) (P : Rect) (x : Site) :
    x ∈ (stretch (send K j P) n).sites ↔
      -((↑(j*n),↑(j*n)) : Site)+x ∈ (stretch P (K*n)).sites := by
  simp only [stretch,send,tilt,Rect.sites,Set.mem_ofPred_eq,Prod.fst_add,Prod.snd_add,
    Prod.fst_neg,Prod.snd_neg,Nat.cast_mul,add_mul,mul_assoc]
  omega

theorem send_geometry (h : Geometry D P Q) (kp : 0 < K) (j : ℕ) :
    Geometry (send K j D) (send K j P) (send K j Q) := by
  have t := tilt_strict kp j
  have s (R : Rect) (a : R.inside D) : (send K j R).inside (send K j D) :=
    ⟨t.monotone a.1,t.monotone a.2.1,t.monotone a.2.2.1,t.monotone a.2.2.2⟩
  refine ⟨⟨t h.size.1,t h.size.2⟩,s _ h.first,s _ h.last,send_segment h.src kp j,
    send_segment h.dst kp j,disjoint_left.mpr ?_⟩
  intro x a b
  have one (R : Rect) : stretch R 1 = R := by simp [stretch]
  have e (R : Rect) := send_mem K j 1 R x
  simp only [one,mul_one] at e
  exact disjoint_left.mp (stretch_apart h.off kp) ((e _).mp a) ((e _).mp b)

#print axioms send_geometry

end Banks.Exact
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
