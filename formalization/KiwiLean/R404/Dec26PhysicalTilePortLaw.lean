import KiwiLean.R404.Dec26CanonicalTilePorts
import KiwiLean.R404.Dec26OpenPairRead
import KiwiLean.R404.Dec25CorridorFixedAperture
import KiwiLean.R398.ArmDomain

/-! Native finite joint-reading front door at one literal FULL-HEX
diameter threshold. The two deterministic ports may touch the physical
wall and can have zero width. The below regular positive apertures
use only the ordinary unmarked list and no component-count assumption. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
open Set Filter MeasureTheory RimRead RimRead.CCKRoom TopologicalSpace KiwiLean.R404.GPSRoom
open KiwiLean.R398.Arm (critical)
open scoped ENNReal Topology Classical
attribute [local instance] ensembleBorelMeas ensembleBorel

abbrev HexCutoffList {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)
    (F:ℕ→Ω→Config)(D:Rect)(b:Bool):=
  FullTileList μ F mesh mesh_pos (fun n=>(room D n).sites) (fun n=>(room D n).finite_sites) b (1/8)

theorem one_critical_hex_read {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsFiniteMeasure μ]
    (F:ℕ→Ω→Config)(mf:∀n,Measurable (F n))(Q:Query)(s:HexCutoffList μ F Q.domain Q.colour)
    {h:ℝ}(hp:0<h):∃q:ℝ,0<q ∧ q<h ∧ eventCauchy μ (fun n=>F n ⁻¹' Q.openAt q q n):=by
  let a (k:Bool):ℝ×ℝ:=if k then lo Q.right else lo Q.left
  let b (k:Bool):ℝ×ℝ:=if k then hi Q.right else hi Q.left
  have g:AxisGap (a false) (b false) (a true) (b true) (1/2):=by
    rcases positive_axis_gap Q.left_active Q.right_active Q.apart with k|k|k|k
    · exact Or.inl (by change (hi Q.left).1+1/2≤(lo Q.right).1;linarith only [k])
    · exact Or.inr (Or.inl (by change (hi Q.right).1+1/2≤(lo Q.left).1;linarith only [k]))
    · exact Or.inr (Or.inr (Or.inl (by change (hi Q.left).2+1/2≤(lo Q.right).2;linarith only [k])))
    · exact Or.inr (Or.inr (Or.inr (by change (hi Q.right).2+1/2≤(lo Q.left).2;linarith only [k])))
  have m:Measurable (fun x=>rectScore a b (s.K x)):=(continuous_rectScore ..).measurable.comp s.measurableLimit
  have mn:0<min h (1/8:ℝ):=lt_min hp (by norm_num)
  obtain ⟨q,⟨qp,qb⟩,good⟩:=KiwiLean.R404.UnmarkedArea.common_area_continuity_level μ
    (fun _ x=>rectScore a b (s.K x)) (fun _=>m) mn
  obtain ⟨qh,small⟩:=lt_min_iff.mp qb
  have reg:∀ᵐx ∂μ,rectScore a b (s.K x)≠q:=by
    apply ae_iff.mpr;simpa only [not_not] using good 0
  have C:=canonical_read_limit μ F mf mesh mesh_pos mesh_inf (fun n=>(room Q.domain n).sites)
    (fun n=>(room Q.domain n).finite_sites) Q.colour a b g qp (by linarith only [small])
    (by linarith only [small]) (by norm_num) s reg
  exact ⟨q,qp,qh,eventCauchy_of_read_limit μ _ _ C⟩

#print axioms one_critical_hex_read
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
end
