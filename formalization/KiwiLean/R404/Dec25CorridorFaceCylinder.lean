import KiwiLean.R404.Dec25CorridorHexFaceArms
import KiwiLean.R404.Dec25CorridorArmCylinder

/-! Literal face-arm events are finite cylinders even for an arbitrary
finite outer mask: the colors on either adjacent side of the two rims
are not queried. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
open Set MeasureTheory

def faceDisk (R:ℝ)(s:ℕ):Set Config:=literalAnnulus {q|euclideanRadius q<R} s

theorem literal_reads {s:ℕ}{O:Set Site}:ReadsColors (O\boxAround 0 s) (literalAnnulus O s):=by
  have move {u v:Config}(eq:EqOn u v (O\boxAround 0 s))(present:u∈literalAnnulus O s):v∈literalAnnulus O s:=by
    obtain ⟨A⟩:=present
    refine ⟨⟨A.phase,A.start,A.stop,A.inner,A.outer,A.cyclic,A.path,A.simple,A.apart,?_⟩⟩
    intro i z h
    obtain ⟨inside,outside,live⟩:=A.covered i z h
    exact ⟨inside,outside,(eq ⟨inside,outside⟩).symm.trans live⟩
  intro u v eq
  exact ⟨move eq,move eq.symm⟩

theorem face_measurable (R:ℝ)(s:ℕ):MeasurableSet (faceDisk R s):=
  literal_reads.measurableSet ((finite_euclideanDisk _).subset sdiff_subset)

theorem face_inner {R:ℝ}{s:ℕ}(space:2*((s:ℝ)+1)<R):
    ∀ x:Site,latticeDist 0 x=s+1 → euclideanRadius x<R:=by
  intro x rad
  have le:=euclideanRadius_le_two_latticeDist_zero x
  rw [rad] at le
  push_cast at le
  exact le.trans_lt space

#print axioms face_measurable
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
end
