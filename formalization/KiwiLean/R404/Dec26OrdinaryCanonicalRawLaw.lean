import KiwiLean.R404.Dec26OrdinaryRationalBracket
import KiwiLean.R404.Dec26RegularDilationReads

/-! Full finite joint prices of open terminals on raw integer rooms,
from ordinary UNMARKED closed-boundary ensembles on arbitrary buffered
rectangle digitizations instead. The dilation need not be rational or
a law-preserving symmetry of the continuum. Exact microscopic
cofinality recovers every mesh. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
open Set Filter MeasureTheory RimRead KiwiLean.R404.GPSRoom
open KiwiLean.R398.Arm (critical)
open scoped ENNReal Topology Classical

private theorem scale_window {M t s:ℝ}(h:Admissible M t s):
    ∃ρ:ℝ,0<ρ ∧ ∀u:ℝ,s-ρ<u→u<s+ρ→Admissible M t u:=by
  have continuousPrice:Continuous (fun u:ℝ=>M*u+t):=by fun_prop
  have g:∀ᶠu in 𝓝 s,1/2<u:=(isOpen_Ioi.mem_nhds h.1)
  have w:∀ᶠu in 𝓝 s, M*u+t∈Ioo 0 (1/8:ℝ):=continuousPrice.continuousAt (isOpen_Ioo.mem_nhds h.2)
  obtain ⟨r,rp,yr⟩:=Metric.mem_nhds_iff.mp (g.and w)
  refine ⟨r,rp,fun u lu ru=>yr ?_⟩
  rw [Metric.mem_ball,Real.dist_eq,abs_lt];constructor <;> linarith only [lu,ru]

theorem finite_open_from_ordinary_rectangles {Ω I:Type*}[MeasurableSpace Ω][Fintype I]
    (μ:Measure Ω)[IsProbabilityMeasure μ](F:ℕ→Ω→Config)
    (mp:∀n,MeasurePreserving (F n) μ (siteLaw critical))(Q:I→Query)
    (ordinary:∀i,RoomProvider μ F (Q i))(accept:(I→Bool)→Prop){h:ℝ}(hp:0<h):
    ∃d:I→ℝ,(∀i,0<d i ∧ d i<h) ∧ ∃v:ℝ,Tendsto (fun n=>(siteLaw critical).real
      {x|accept (fun i=>decide (x∈(Q i).openAt (d i) (d i) n))}) atTop (𝓝 v):=by
  choose M _ slope using fun i=>slope_exists (Q i)
  choose t p density mono bound prices using fun i=>
    local_spectra (ordinary i) (fun n=>(mp n).measurable) (M i) (slope i)
  let J:=I×RationalInterval
  let width (s:ℝ)(j:J):=(M j.1*s+t j.1 j.2)/s
  let A (s:ℝ)(j:J)(n:ℕ):Set Ω:=F n ⁻¹' (Q j.1).openAt (width s j) (width s j) (subMesh s n)
  obtain ⟨s,range,good⟩:=regular_dilation_reads μ A
    (fun j s=>Admissible (M j.1) (t j.1 j.2) s) (fun j=>p j.1 j.2)
    (fun j=>mono _ _) (fun j=>bound _ _) (show (3:ℝ)/4<1 by norm_num) (by
      intro s range j hs
      obtain ⟨ρ,rp,win⟩:=scale_window hs
      refine ⟨ρ,rp,?_⟩
      intro a b la as' sb ub
      have ha:=win a la (as'.trans (by linarith only [rp]))
      have hb:=win b ((show s-ρ<s by linarith only [rp]).trans sb) ub
      obtain ⟨L,U,B,ref,Lp,Up,fit⟩:=rational_raw_bracket (ordinary j.1) mp (slope j.1) hs
        range.2.le ha hb as' sb
      exact ⟨L,U,B,ref,(prices j.1 j.2 a ha).congr (fun n=>(Lp n).symm),
        (prices j.1 j.2 b hb).congr (fun n=>(Up n).symm),fit⟩)
  have sp:0<s:=by linarith only [range.1]
  have fraction:1/2<s:=by linarith only [range.1]
  let e:=min (s*h) (1/8:ℝ)
  have ep:0<e:=lt_min (mul_pos sp hp) (by norm_num)
  choose j pos small using fun i=>density i (M i*s) e ep
  have select(i:I):Admissible (M i) (t i (j i)) s:=⟨fraction,pos i,(small i).trans_le (min_le_right ..)⟩
  let d(i:I):ℝ:=width s (i,j i)
  have size(i:I):0<d i ∧ d i<h:=by
    refine ⟨div_pos (pos i) sp,(div_lt_iff₀ sp).mpr ?_⟩
    simpa only [mul_comm h s] using (small i).trans_le (min_le_left (s*h) (1/8:ℝ))
  refine ⟨d,size,?_⟩
  exact finite_price_of_one_dilation μ (siteLaw critical) F mp (fun i=>(Q i).openAt (d i) (d i))
    (fun i n=>measurable_colourCross ..) sp range.2.le (fun i=>good (i,j i) (select i)) accept

#print axioms finite_open_from_ordinary_rectangles
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
end
