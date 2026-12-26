import KiwiLean.R404.Dec26OrdinarySoftBuffers
import KiwiLean.R404.Dec26DenseApertureIntercepts

/-! A nested affine family with *strict room* for both banks, even
when the original terminal sits on the room boundary or is only one
point. This is a geometric and countable choice argument. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
open Set Filter MeasureTheory RimRead
open scoped Topology Classical

def Lcorner (Q:Query)(o:ℝ×ℝ)(r w:ℝ)(i:Bool):ℝ×ℝ:=centeredLow Q o r i-(w,w)
def Hcorner (Q:Query)(o:ℝ×ℝ)(r w:ℝ)(i:Bool):ℝ×ℝ:=centeredHigh Q o r i+(w,w)

theorem slope_exists (Q:Query):∃M:ℝ,0<M ∧ ∀i:Bool,
    (lo (Q.bank i)).1-(mid Q.domain).1<M ∧ (lo (Q.bank i)).2-(mid Q.domain).2<M ∧
    -M<(hi (Q.bank i)).1-(mid Q.domain).1 ∧ -M<(hi (Q.bank i)).2-(mid Q.domain).2:=by
  let l i:=lo (Q.bank i)-mid Q.domain
  let h i:=hi (Q.bank i)-mid Q.domain
  let v (i:Bool):ℝ:=max (max (l i).1 (l i).2) (max (-(h i).1) (-(h i).2))
  let M:=1+max 0 (max (v false) (v true))
  have p:0<M:=by dsimp only [M];linarith only [le_max_left 0 (max (v false) (v true))]
  have up(i:Bool):v i<M:=by
    dsimp only [M]
    cases i
    · linarith only [(le_max_left (v false) (v true)).trans (le_max_right 0 _)]
    · linarith only [(le_max_right (v false) (v true)).trans (le_max_right 0 _)]
  refine ⟨M,p,?_⟩
  intro i
  have a:(l i).1≤v i:=(le_max_left ..).trans (le_max_left ..)
  have b:(l i).2≤v i:=(le_max_right ..).trans (le_max_left ..)
  have c:-(h i).1≤v i:=(le_max_left ..).trans (le_max_right ..)
  have d:-(h i).2≤v i:=(le_max_right ..).trans (le_max_right ..)
  exact ⟨a.trans_lt (up i),b.trans_lt (up i),by change -M<(h i).1;linarith only [c,up i],
    by change -M<(h i).2;linarith only [d,up i]⟩

theorem sloping_box_strict (Q:Query)(o:ℝ×ℝ)(M t r s:ℝ)(rs:r<s)
    (i:Bool)(x:(lo (Q.bank i)).1-(mid Q.domain).1<M)
    (y:(lo (Q.bank i)).2-(mid Q.domain).2<M)
    (z:-M<(hi (Q.bank i)).1-(mid Q.domain).1)
    (w:-M<(hi (Q.bank i)).2-(mid Q.domain).2):
    strictBox (Lcorner Q o r (M*r+t) i) (Hcorner Q o r (M*r+t) i)
      (Lcorner Q o s (M*s+t) i) (Hcorner Q o s (M*s+t) i):=by
  dsimp [strictBox,Lcorner,Hcorner,centeredLow,centeredHigh]
  exact ⟨by nlinarith only [mul_pos (sub_pos.mpr rs) (sub_pos.mpr x)],
    by nlinarith only [mul_pos (sub_pos.mpr rs) (sub_pos.mpr z)],
    by nlinarith only [mul_pos (sub_pos.mpr rs) (sub_pos.mpr y)],
    by nlinarith only [mul_pos (sub_pos.mpr rs) (sub_pos.mpr w)]⟩

theorem regular_reference {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[SFinite μ]
    (score:Ω→ℝ)(m:Measurable score){p:ℝ→Prop}{x:ℝ}(neigh:∀ᶠq in 𝓝 x,p q):
    ∃q,p q ∧ ∀ᵐv ∂μ,score v≠q:=by
  let bad:Set ℝ:={t|0<μ {ω|score ω=t}}
  have count:bad.Countable:=Measure.countable_meas_level_set_pos m
  obtain ⟨δ,dp,bd⟩:=Metric.mem_nhds_iff.mp neigh
  obtain ⟨q,hq,open'⟩:=(count.dense_compl ℝ).exists_mem_open Metric.isOpen_ball (Metric.nonempty_ball.mpr dp)
  refine ⟨q,bd open',?_⟩
  apply ae_iff.mpr
  have Z:¬0<μ {u|score u=q}:=hq
  simpa only [not_not] using (nonpos_iff_eq_zero.mp (not_lt.mp Z))

#print axioms slope_exists
#print axioms sloping_box_strict
#print axioms regular_reference
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
end
