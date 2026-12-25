import KiwiLean.R404.RingSignedSparePair
/-! # Signed BK for true same- or mixed-colour contacts and one disjoint continuation -/
noncomputable section
namespace KiwiLean.R404.Triangular.Shore
open Set MeasureTheory KiwiLean.R398.Arm
open KiwiLean.R398 (flipColors)
open scoped Classical
def rimWhiteSpare (A C:Set Config):Set Config:=
  (disjointColorOccurrence A C ∩ (flipColors ⁻¹' A)) ∪ disjointColorOccurrence (disjointColorOccurrence A A) C
def rimSignedSpare (A C:Set Config):Set Config:=rimWhiteSpare A C ∪ (flipColors ⁻¹' rimWhiteSpare A C)
theorem signed_spare_BK {V:Set Site} (fin:V.Finite) {A C:Set Config} (a:ReadsColors V A)
    (c:ReadsColors V C) (ai:IncreasingColors A) (ci:IncreasingColors C):
    (siteLaw critical).real (rimSignedSpare A C) ≤
      4*((siteLaw critical).real (A∩(flipColors ⁻¹' A))*(siteLaw critical).real C):=by
  let μ:=siteLaw critical
  let s:=μ.real (A∩(flipColors ⁻¹' A))*μ.real C
  have w:μ.real (rimWhiteSpare A C)≤2*s:=
    (measureReal_union_le (μ:=μ) _ _).trans ((add_le_add (rim_mixed_BK fin a c ai ci) (rim_double_BK fin a c ai ci)).trans_eq (two_mul s).symm)
  exact (measureReal_union_le (μ:=μ) (rimWhiteSpare A C) (flipColors ⁻¹' rimWhiteSpare A C)).trans
    ((add_le_add w ((rim_flip_le _).trans w)).trans_eq (show 2*s+2*s=4*s by ring))
#print axioms signed_spare_BK
end KiwiLean.R404.Triangular.Shore
