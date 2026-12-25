import KiwiLean.R033.PhysicalStreamDefs
import KiwiLean.R033.PhysicalErrorMoment
import KiwiLean.R033.PhysicalFourBox
import KiwiLean.R033.OrientationWeight
import KiwiLean.R033.MiddleBlock
/-! One shared tuple of marks indexes all four physical Gaussian
readouts: one tag for each end block and just ONE for the middle,
irrespective of the sign or reciprocal used by a channel. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
abbrev KacTag (h:ℕ):=Option (Fin (prefixCover h) ⊕ Fin (prefixCover h))
def tagFlip {h:ℕ}:KacTag h→Bool
  | some (.inr _) => true
  | _=>false
def tagCenter (h:ℕ):KacTag h→Fin 4→ℝ
  | none,_=>log ((h:ℝ)+2)
  | some (.inl j),i=>if readRev i then log ((h:ℝ)+2) else log (actualStart j.val)
  | some (.inr j),i=>if readRev i then log (actualStart j.val) else log ((h:ℝ)+2)
theorem tag_terminal {h:ℕ}(j:KacTag h)(i:Fin 4)(H:physicalTerminal (tagFlip j) i=true):
    tagCenter h j i=log ((h:ℝ)+2):=by
  cases j with
  | none=>rfl
  | some j=>cases j with
    | inl j=>change readRev i=true at H; simp only [tagCenter,H,ite_true]
    | inr j=>
      have t:i.val<2:=of_decide_eq_true H
      simp only [tagCenter,readRev,decide_eq_false_iff_not.mpr (not_le_of_gt t),Bool.false_eq_true,ite_false]

def originalTagMark (F:FBM (1/2))(n:ℕ)(z:Fin 3→DyadicWorld F):KacTag (2*(n/4))→ℝ
  | none=>middleMark n (((2*(n/4):ℕ):ℝ)+2) (ordinaryPhysicalStream F (z 2))
  | some (.inl j)=>physicalErrorMark F (2^j.val) (((2*(n/4):ℕ):ℝ)+2) (z 0 j.val)
  | some (.inr j)=>physicalErrorMark F (2^j.val) (((2*(n/4):ℕ):ℝ)+2) (z 1 j.val)

theorem bounded_tag_charge {a d b v:ℝ}(_a0:0≤a)(a3:a≤3)(d0:0≤d)(H:d≤b)(v0:0≤v):
    a*d*v≤3*b*v:=mul_le_mul_of_nonneg_right (mul_le_mul a3 H d0 (by norm_num)) v0

theorem originalTagMark_nonnegative (F:FBM (1/2))(n:ℕ)(z:Fin 3→DyadicWorld F)
    (j:KacTag (2*(n/4))):0≤originalTagMark F n z j:=by
  cases j with
  | none=>exact div_nonneg (sum_nonneg fun _ _=>abs_nonneg _) (sqrt_nonneg _)
  | some j=>cases j <;>exact add_nonneg (sqrt_nonneg _) (mul_nonneg (sqrt_nonneg _) (add_nonneg (blockHeight_nonneg ..) (blockHeight_nonneg ..)))

#print axioms originalTagMark_nonnegative
end KiwiLean.R033
