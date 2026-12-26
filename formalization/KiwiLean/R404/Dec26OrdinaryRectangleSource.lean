import KiwiLean.R404.Dec25CorridorAnnularMass
import KiwiLean.R404.Dec26CanonicalTilePorts
import KiwiLean.R404.Dec26BufferedIntegerRooms
import KiwiLean.R404.Dec26IntegerRoomQueries

/-! Source contract using ordinary CCK rectangular digitizations at
positive area scale, not marked or raw integer-room laws. Every choice
uses the same microscopic configuration. A separate version proves the
buffered property from enclosure plus convergence of the unmarked rim. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
open Set Filter MeasureTheory RimRead KiwiLean.R404.GPSRoom
open scoped ENNReal Topology Classical
attribute [local instance] ensembleBorelMeas ensembleBorel

structure OrdinaryRectangle {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)(F:ℕ→Ω→Config)
    (a b:ℝ×ℝ)(col:Bool) where
  sites:ℕ→Set Site
  finite:∀n,(sites n).Finite
  geometry:BufferedRoom mesh sites a b
  list:FullTileList μ F mesh mesh_pos sites finite col (1/8)

def Query.bank (Q:Query)(i:Bool):Rect:=if i then Q.right else Q.left

def centeredLow (Q:Query)(o:ℝ×ℝ)(s:ℝ)(i:Bool):ℝ×ℝ:=o+s•(lo (Q.bank i)-mid Q.domain)
def centeredHigh (Q:Query)(o:ℝ×ℝ)(s:ℝ)(i:Bool):ℝ×ℝ:=o+s•(hi (Q.bank i)-mid Q.domain)

private theorem push_gap (o c l h r:ℝ)(lr:l+1≤h)(rr:1/2<r):
    o+r*(l-c)+1/2≤o+r*(h-c):=by
  nlinarith only [rr,mul_nonneg (show 0≤r by linarith) (show 0≤h-l-1 by linarith)]

theorem moved_axis_gap (Q:Query)(o:ℝ×ℝ){r:ℝ}(rr:1/2<r):
    AxisGap (centeredLow Q o r false) (centeredHigh Q o r false)
      (centeredLow Q o r true) (centeredHigh Q o r true) (1/2):=by
  rcases positive_axis_gap Q.left_active Q.right_active Q.apart with h|h|h|h
  · exact Or.inl (push_gap o.1 (mid Q.domain).1 _ _ r h rr)
  · exact Or.inr (Or.inl (push_gap o.1 (mid Q.domain).1 _ _ r h rr))
  · exact Or.inr (Or.inr (Or.inl (push_gap o.2 (mid Q.domain).2 _ _ r h rr)))
  exact Or.inr (Or.inr (Or.inr (push_gap o.2 (mid Q.domain).2 _ _ r h rr)))

def rawAperture (Q:Query)(o:ℝ×ℝ)(r w:ℝ)(V:ℕ→Set Site)(n:ℕ):Set Config:=
  apertureRead (mesh n) (V n) Q.colour (centeredLow Q o r) (centeredHigh Q o r) w

theorem canonical_local_price {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsFiniteMeasure μ]
    (F:ℕ→Ω→Config)(m:∀n,Measurable (F n))(Q:Query)(o a b:ℝ×ℝ)
    (D:OrdinaryRectangle μ F a b Q.colour){r q:ℝ}(rr:1/2<r)(qp:0<q)(small:q<1/8)
    (regular:∀ᵐx ∂μ,rectScore (centeredLow Q o r) (centeredHigh Q o r) (D.list.K x)≠q):
    eventCauchy μ (fun n=>F n ⁻¹' rawAperture Q o r q D.sites n) ∧
      ∃p:ℝ,Tendsto (fun n=>μ.real (F n ⁻¹' rawAperture Q o r q D.sites n)) atTop (𝓝 p):=by
  have E:=canonical_read_limit μ F m mesh mesh_pos mesh_inf D.sites D.finite Q.colour
    (centeredLow Q o r) (centeredHigh Q o r) (moved_axis_gap Q o rr) qp (by linarith only [small])
    (by linarith only [small]) (by norm_num) D.list regular
  have H:=eventCauchy_of_read_limit μ _ _ E
  exact ⟨H,eventCauchy_has_mass μ H⟩

#print axioms moved_axis_gap
#print axioms canonical_local_price
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
end
