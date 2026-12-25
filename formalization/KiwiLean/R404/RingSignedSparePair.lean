import KiwiLean.R404.RingSignedSpareBasic
/-! # The mixed and monochrome disjoint-witness terms on the actual critical law -/
noncomputable section
namespace KiwiLean.R404.Triangular.Shore
open Set MeasureTheory KiwiLean.R398.Arm
open KiwiLean.R398 (flipColors)
open scoped Classical
theorem rim_mixed_BK {V:Set Site} (fin:V.Finite) {A C:Set Config} (a:ReadsColors V A)
    (c:ReadsColors V C) (ai:IncreasingColors A) (ci:IncreasingColors C):
    (siteLaw critical).real (disjointColorOccurrence A C ∩ (flipColors ⁻¹' A))≤
      (siteLaw critical).real (A∩(flipColors ⁻¹' A))*(siteLaw critical).real C:=
  siteLaw_BK_decreasing critical fin (A:=A) (B:=flipColors ⁻¹' A) (C:=C) a (rim_dark_reads a) c ai (rim_dark_dec ai) ci
theorem rim_double_BK {V:Set Site} (fin:V.Finite) {A C:Set Config} (a:ReadsColors V A)
    (c:ReadsColors V C) (ai:IncreasingColors A) (ci:IncreasingColors C):
    (siteLaw critical).real (disjointColorOccurrence (disjointColorOccurrence A A) C)≤
      (siteLaw critical).real (A∩(flipColors ⁻¹' A))*(siteLaw critical).real C:=by
  have b:=siteLaw_BK_decreasing critical fin (A:=disjointColorOccurrence A A) (B:=univ) (C:=C)
    (rim_disjoint_reads a a) (fun _ _ _=>iff_of_true trivial trivial) c
    (ai.disjointColorOccurrence ai) (fun _ _ _ _=>trivial) ci
  simp only [inter_univ] at b
  exact b.trans (mul_le_mul_of_nonneg_right (siteLaw_BK_complement fin a a ai ai) measureReal_nonneg)
#print axioms rim_double_BK
end KiwiLean.R404.Triangular.Shore
