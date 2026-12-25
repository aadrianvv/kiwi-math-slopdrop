import KiwiLean.R033.RightPrefixUniform
/-! Genuine physical right read and its unnormalized cumulative error. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
def rightReference (F:FBM (1/2)) (z:DyadicWorld F)(h:ℕ)(J:ℝ)(sg rev:Bool)(w:ℝ):ℝ:=
  ∑i∈range (prefixCover h),rightBrown F (if sg then (z i).1.2 else (z i).1.1) rev w ((h:ℝ)+2) J
       (actualStart i) (min ((h:ℝ)+2) (2*actualStart i))
def rightBudget (F:FBM (1/2)) (z:DyadicWorld F)(h:ℕ):ℝ:=
  ∑i∈range (prefixCover h),sqrt (actualStart i)*physicalMark F (2^i) (z i)


theorem right_end_errors {L U M L' U' u v b K:ℝ}
   (hl:|L-L'|≤(1+K)*u)(hu:|U-U'|≤(1+K)*v)(hm:|M|≤b):
   |L+M+U-(L'+U')|≤(1+K)*(u+v)+b:=by
  rw [show L+M+U-(L'+U')=(L-L')+(U-U')+M by ring]
  exact ((abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add hl hu)) hm)).trans_eq (by ring)
#print axioms right_end_errors
end KiwiLean.R033