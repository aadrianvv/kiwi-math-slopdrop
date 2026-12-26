import KiwiLean.R404.RingRoughRelocateSnapshot

/-! Insert new cut levels into a reference system. The previous
roundings are retained at every other level, including old levels
that happen to be arbitrarily close in physical coordinates. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
structure Insertion (I : Type) where
  loc : I → ℝ
  line : I → Level
  rate : ∀ i, Slope (line i) (loc i)
  split : Function.Injective loc

namespace Insertion
variable {I : Type} (J : Insertion I) (L : Lines)

def extend : Lines where
  cut x := if h : x ∈ range J.loc then J.line h.choose else L.cut x
  tracks x := by
    split
    next h =>
      have t := J.rate h.choose
      rw [h.choose_spec] at t
      exact t
    exact L.tracks x

theorem exact_at (i : I) : ExactCut (J.extend L) (J.line i) := by
  refine ⟨J.loc i,?_⟩
  have yes : J.loc i ∈ range J.loc := ⟨i,rfl⟩
  have eq := J.split yes.choose_spec
  simp only [extend,dite_eq_left yes,eq]
  exact EventuallyEq.rfl

theorem old {x : ℝ} (absent : ∀ i, J.loc i ≠ x) :
    (J.extend L).cut x = L.cut x := by
  have no : x ∉ range J.loc := by rintro ⟨i,e⟩;exact absent i e
  simp only [extend,dite_eq_right no]

def Away (A : Banks) := ∀ i, J.loc i ∉ grades A

variable {L} {A : Banks}

theorem promote (off : J.Away A) (h : Stamped L A) : Stamped (J.extend L) A := by
  intro d hd f hf
  refine ⟨grade f,?_⟩
  rw [J.old L (fun i eq => off i (eq.symm ▸ grade_mem hd hf))]
  exact (h d hd f hf).same

theorem preserve (off : J.Away A) (h : AlignedSet L A) : AlignedSet (J.extend L) A := by
  intro d hd
  have step (f) (hf : f ∈ margins d) : Tracks (J.extend L) f := by
    obtain ⟨x,k,eq⟩ := (h d hd).tracks f hf
    have slope : Slope f x := ((L.tracks x).add k).congr' (eq.mono fun _ e => by simp only [e])
    have mem : x ∈ grades A := slope.grade_eq ▸ grade_mem hd hf
    refine ⟨x,k,?_⟩
    rw [J.old L (fun i e => off i (e.symm ▸ mem))]
    exact eq
  simp only [margins,Finset.forall_mem_insert,Finset.mem_singleton,forall_eq] at step
  exact ⟨by simpa only [sub_add_cancel] using step.1.add 1,step.2.1,
    by simpa only [sub_add_cancel] using step.2.2.1.add 1,step.2.2.2⟩
end Insertion

theorem Stamped.aligned {A : Banks} {L : Lines} (h : Stamped L A) : AlignedSet L A := by
  intro d hd
  have r := h d hd
  simp only [margins,Finset.forall_mem_insert,Finset.mem_singleton,forall_eq] at r
  exact ⟨by simpa only [sub_add_cancel] using r.1.tracks.add 1,r.2.1.tracks,
    by simpa only [sub_add_cancel] using r.2.2.1.tracks.add 1,r.2.2.2.tracks⟩

#print axioms Insertion.preserve
#print axioms Stamped.aligned
end Banks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
