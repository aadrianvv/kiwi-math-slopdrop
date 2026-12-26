import KiwiLean.R007.ExactSixRealMarks
import KiwiLean.R007.ExactCofinalIncoming
/-! Along any realized cofinal sequence: the two observed low triples
supply BOTH original integer-area fibers, both duration drifts, both
early sign minima, and both signed terminal-entrance offsets. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped ENNReal Topology
structure SharedIncoming (a:ℝ)(size:ℕ→ℕ) where
  L:ℕ→ℕ
  w:ℕ→ℕ
  v:ℕ→ℕ
  lp:∀k,0<L k
  x:∀k,ArrayPair (L k)
  y:∀k,ArrayPair (L k)
  u:ℝ
  z:ℝ
  A:ℝ×ℝ×ℝ
  B:ℝ×ℝ×ℝ
  cut:Tendsto (fun k=>knot (SideCLT.temperature (size k)) (L k) 0) atTop (𝓝 a)
  sx:Tendsto (fun k=>SideCLT.loc (SideCLT.temperature (size k)) (L k+w k)) atTop (𝓝 u)
  sy:Tendsto (fun k=>SideCLT.loc (SideCLT.temperature (size k)) (L k+v k)) atTop (𝓝 z)
  tx:Tendsto (fun k=>normalizedLowTriple (SideCLT.temperature (size k)) (SideCLT.temperature_pos (size k)) (lp k) ((x k).1,(y k).1)) atTop (𝓝 A)
  ty:Tendsto (fun k=>normalizedLowTriple (SideCLT.temperature (size k)) (SideCLT.temperature_pos (size k)) (lp k) ((y k).2,(x k).2)) atTop (𝓝 B)
namespace SharedIncoming
variable {a:ℝ}{size:ℕ→ℕ}
def leftRec (S:SharedIncoming a size):CofinalIncoming a size where
  L:=S.L
  w:=S.w
  low:=S.x
  u:=S.u
  v:=S.A.2.1+S.B.2.2
  cut:=S.cut
  side:=S.sx
  early:=(six_marks_give_all _ _ S.L S.lp S.x S.y S.A S.B S.tx S.ty).1
def rightRec (S:SharedIncoming a size):CofinalIncoming a size where
  L:=S.L
  w:=S.v
  low:=S.y
  u:=S.z
  v:=S.A.2.2+S.B.2.1
  cut:=S.cut
  side:=S.sy
  early:=(six_marks_give_all _ _ S.L S.lp S.x S.y S.A S.B S.tx S.ty).2.1
def limitOffset {I:Type*}(S:SharedIncoming a size)(t:I→ℝ):Bool×Option I→ℝ:=
  limitGridOffset t S.A.1 S.B.1 (S.A.2.1-S.A.2.2) (S.B.2.1-S.B.2.2) S.u S.z
theorem offset_converges {I:Type*}(S:SharedIncoming a size)(sc:Tendsto size atTop atTop)(t:I→ℝ):
    Tendsto (fun k=>trueGridOffset t (SideCLT.temperature (size k)) (SideCLT.originalTilt (size k))
      (S.w k) (S.v k) (S.lp k) (S.x k) (S.y k)) atTop (𝓝 (S.limitOffset t)):=by
  obtain ⟨_,_,tr,tc,er,ec⟩:=six_marks_give_all _ _ S.L S.lp S.x S.y S.A S.B S.tx S.ty
  exact genuine_grid_offset_limit t (fun k=>SideCLT.temperature (size k)) (fun k=>SideCLT.temperature_pos (size k))
    (SideCLT.temperature_large.comp sc) S.L S.w S.v S.lp S.x S.y S.sx S.sy tr tc er ec
#print axioms offset_converges
end SharedIncoming
end KiwiLean.R007.BlockFourier.MacroBridge
